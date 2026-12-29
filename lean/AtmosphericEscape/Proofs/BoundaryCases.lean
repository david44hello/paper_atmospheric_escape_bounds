-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AtmosphericEscape.Defs.Basic
public import AtmosphericEscape.Proofs.Core

/-!
# Boundary and Zero-Cooling Cases (Theorems 1, 2(b)(1), and 3)

Proves the named degenerate and zero-cooling branches on a `RocheShell` without extraneous
positivity hypotheses:
1. `thm_1_energy_limit_zero_cooling`: Global 3D Roche energy limit `Mdot ΔΦ ≤ E_in` (with
   normalized bound `dimY ≤ 1` for `E_in > 0`), without requiring `Λ₀ > 0`, monotone ascent,
   or `F_nonadv ≥ 0`.
2. `thm_2b_photon_limit`: Standalone 3D Owen–Alvarez net ion-flux photon limit
   `Ndot_{+,esc} - Ndot_{+,0} ≤ N_phot` on `RocheShell` and `IonFlow` requiring only `α_B ≥ 0`
   (no `α_min > 0`, no post-front shell, and no `u_rms > 0`).
3. `thm_3_closed_zero_outflow`: Single closed equipotential level (`u_n = 0` a.e. on `Σ_φ`)
   forces `Mdot = 0`.
-/

@[expose] public section

namespace AtmosphericEscape.Proofs

open MeasureTheory Filter Topology

/-- **Theorem 1 / 2(a) / 3 (`Λ₀ = 0` energy-limit branch):**
For any steady 3D flow `F` on `S : RocheShell` with `0 ≤ F.F_tot S.Φ_L`, the exact 3D Roche
energy limit `F.Mdot * S.dPhi ≤ F.E_in` holds (and `F.dimY ≤ 1` when `0 < F.E_in`), without
requiring `Λ₀ > 0`, monotone ascent, or `F_nonadv ≥ 0`. -/
theorem thm_1_energy_limit_zero_cooling (S : RocheShell) (F : SteadyFlow S)
    (hExit : 0 ≤ F.F_tot S.Φ_L) :
    F.Mdot * S.dPhi ≤ F.E_in ∧ (0 < F.E_in → F.dimY ≤ 1) := by
  have h2 := (lemma_2_energy_flux S F ⟨S.hΦ.le, le_rfl⟩).2
  have hcoQ := (lemma_1_coarea_div_grad S le_rfl S.hΦ.le le_rfl F.Q_abs
    (by rw [domBand_eq_dom]; exact F.hQ_int)).2.2
  have hcoΛ := (lemma_1_coarea_div_grad S le_rfl S.hΦ.le le_rfl F.Λ_cool
    (by rw [domBand_eq_dom]; exact F.hΛ_int)).2.2
  rw [domBand_eq_dom] at hcoQ hcoΛ
  have hC_nonneg : 0 ≤ ∫ s in S.Φ₀..S.Φ_L, F.C_tilde s := by
    have : ∫ s in S.Φ₀..S.Φ_L, F.C_tilde s = ∫ x in S.dom, F.Λ_cool x := hcoΛ.symm
    rw [this]
    exact setIntegral_nonneg S.isOpen_dom.measurableSet (fun x _ => F.hΛ_nonneg x)
  have hQ_eq : ∫ s in S.Φ₀..S.Φ_L, F.Q_tilde s = F.P_XUV := hcoQ.symm
  have hbound : F.Mdot * S.dPhi ≤ F.E_in := by
    unfold RocheShell.dPhi SteadyFlow.E_in
    linarith
  refine ⟨hbound, fun hEin => ?_⟩
  unfold SteadyFlow.dimY
  exact (div_le_one hEin).mpr hbound

/-- **Theorem 2(b)(1) (Standalone 3D Owen–Alvarez photon limit):**
For any steady 3D ion flow `I` on `S : RocheShell` with non-negative recombination `α_B ≥ 0` on
`S.dom`, `I.NdotAt S.Φ_L - I.NdotAt S.Φ₀ ≤ I.N_phot` holds (without `α_min > 0`,
post-front flux ordering, or positive rms speed). -/
theorem thm_2b_photon_limit (S : RocheShell) (I : IonFlow S)
    (hα_nonneg : ∀ x ∈ S.dom, 0 ≤ I.α_B x) :
    I.NdotAt S.Φ_L - I.NdotAt S.Φ₀ ≤ I.N_phot := by
  have hdiv_eq : ∀ x ∈ S.domBand S.Φ₀ S.Φ_L,
      div3 (fun y => I.n_ion y • I.u y) x = I.Γ_ion x * I.n_neut x - I.α_B x * (I.n_ion x) ^ 2 :=
    fun x hx => I.ion_cont x hx.1
  have hIon_sub : IntegrableOn (fun x => I.Γ_ion x * I.n_neut x) (S.domBand S.Φ₀ S.Φ_L) volume := by
    rw [domBand_eq_dom]; exact I.hIonSrc_int
  have hRec_sub : IntegrableOn (fun x => I.α_B x * (I.n_ion x) ^ 2) (S.domBand S.Φ₀ S.Φ_L) volume := by
    rw [domBand_eq_dom]; exact I.hRecomb_int
  have hdiv_int : IntegrableOn (div3 (fun y => I.n_ion y • I.u y)) (S.domBand S.Φ₀ S.Φ_L) volume :=
    (hIon_sub.sub hRec_sub).congr_fun (fun x hx => (hdiv_eq x hx).symm)
      (isOpen_domBand S S.Φ₀ S.Φ_L).measurableSet
  have hgg := S.gauss_green_band le_rfl S.hΦ le_rfl (fun y => I.n_ion y • I.u y)
    (I.hFlux_cd.mono (domBand_subset_dom S S.Φ₀ S.Φ_L))
    (I.hFlux_cont.mono (closure_mono (domBand_subset_dom S S.Φ₀ S.Φ_L)))
    hdiv_int
    (I.hFlux_trace S.Φ₀ ⟨le_rfl, S.hΦ.le⟩)
    (I.hFlux_trace S.Φ_L ⟨S.hΦ.le, le_rfl⟩)
  change ∫ x in S.domBand S.Φ₀ S.Φ_L, div3 (fun y => I.n_ion y • I.u y) x = _ at hgg
  have hlhs : ∫ x in S.domBand S.Φ₀ S.Φ_L, div3 (fun y => I.n_ion y • I.u y) x =
      I.N_phot - ∫ x in S.dom, I.α_B x * (I.n_ion x) ^ 2 := by
    rw [setIntegral_congr_fun (isOpen_domBand S S.Φ₀ S.Φ_L).measurableSet hdiv_eq,
      integral_sub hIon_sub hRec_sub, domBand_eq_dom]
    rfl
  have htr : ∀ ψ ∈ Set.Icc S.Φ₀ S.Φ_L,
      ∫ x in S.surf ψ, inner ℝ (I.n_ion x • I.u x) (outwardNormal S.Φ_eff x) ∂(S.σ ψ) =
        I.NdotAt ψ := by
    intro ψ hψ
    unfold IonFlow.NdotAt
    refine setIntegral_congr_fun (S.measurableSet_surf ψ hψ) fun x _ => ?_
    rw [inner_smul_left]
    simp
  have hrec_nonneg : 0 ≤ ∫ x in S.dom, I.α_B x * (I.n_ion x) ^ 2 :=
    setIntegral_nonneg S.isOpen_dom.measurableSet fun x hx =>
      mul_nonneg (hα_nonneg x hx) (sq_nonneg _)
  rw [hlhs, htr S.Φ_L ⟨S.hΦ.le, le_rfl⟩, htr S.Φ₀ ⟨le_rfl, S.hΦ.le⟩] at hgg
  linarith

/-- **Theorem 3 (Degenerate closed-level branch):**
If `u_n = 0` `σ_φ`-a.e. on some equipotential level `Σ_φ` (`φ ∈ [Φ₀, Φ_L]`), then `F.Mdot = 0`. -/
theorem thm_3_closed_zero_outflow (S : RocheShell) (F : SteadyFlow S)
    {φ : ℝ} (hφ : φ ∈ Set.Icc S.Φ₀ S.Φ_L)
    (hZero : ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)), F.u_n x = 0) :
    F.Mdot = 0 := by
  rw [← (lemma_2_energy_flux S F hφ).1]
  unfold SteadyFlow.MdotAt
  have hae : (fun x => F.ρ x * F.u_n x) =ᵐ[(S.σ φ).restrict (S.surf φ)] fun _ => (0 : ℝ) := by
    filter_upwards [hZero] with x hx
    rw [hx, mul_zero]
  rw [integral_congr_ae hae, integral_zero]

end AtmosphericEscape.Proofs

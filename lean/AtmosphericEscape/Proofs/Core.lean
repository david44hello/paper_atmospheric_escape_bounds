-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AtmosphericEscape.Defs.Basic
public import AtmosphericEscape.Examples.Witnesses
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Core Lemmas (Lemmas 1 and 2)

Proves:
- `div3_grad3`: `∇·(∇f) = Δf` identically in `ℝ³`.
- `contDiffOn_grad3_of_two`: `ContDiffOn ℝ 2 f U → ContDiffOn ℝ 1 (grad3 f) U` on open `U`.
- `domBand_eq_dom`: `S.domBand S.Φ₀ S.Φ_L = S.dom`.
- `lemma_1_gauss_law`: Gauss's law formula `G_grav(φ) = 4π G M_p - 2 Ω² V_int(φ)` and upper bounds
  on a `RocheShell`.
- `lemma_1_coarea_div_grad`: Divided-gradient coarea formula (`L¹` integrable branch) derived from
  `RocheShell.coarea_weighted` and `RocheShell.ae_grad_ne_zero`.
- `lemma_2_energy_flux`: Constant mass-loss rate `MdotAt φ = Mdot` and equipotential energy-flux
  identity `F_tot(φ) - F_tot(Φ₀) + Mdot (φ - Φ₀) = ∫ Q̃ - ∫ C̃` (separate `L¹` budget case).
-/

@[expose] public section

namespace AtmosphericEscape.Proofs

open MeasureTheory Filter Topology AtmosphericEscape.Examples

/-- The Euclidean divergence of the gradient equals the Laplacian identically. -/
theorem div3_grad3 (f : Point3 → ℝ) (x : Point3) :
    div3 (grad3 f) x = laplacian3 f x := by
  unfold div3 laplacian3 grad3 partial3
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfun : (fun y : Point3 => ((EuclideanSpace.equiv (Fin 3) ℝ).symm
      (fun j => fderiv ℝ f y (e3 j))) i) = (fun y : Point3 => fderiv ℝ f y (e3 i)) := by
    ext y
    rfl
  rw [hfun]

/-- If `f` is `C²` on an open set `U ⊆ ℝ³`, then `grad3 f` is `C¹` on `U`. -/
theorem contDiffOn_grad3_of_two {f : Point3 → ℝ} {U : Set Point3}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    ContDiffOn ℝ 1 (grad3 f) U := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by norm_num)
  have hcoord : ContDiffOn ℝ 1 (fun x : Point3 => fun i : Fin 3 => partial3 i f x) U := by
    rw [contDiffOn_pi]
    intro i
    have hev : ContDiff ℝ 1 (fun L : Point3 →L[ℝ] ℝ => L (e3 i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (e3 i)).contDiff
    exact hev.comp_contDiffOn hfd
  have hlin : ContDiff ℝ 1 ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff
  exact hlin.comp_contDiffOn hcoord

/-- The full subshell `domBand Φ₀ Φ_L` equals `S.dom`. -/
theorem domBand_eq_dom (S : RocheShell) : S.domBand S.Φ₀ S.Φ_L = S.dom := by
  ext x
  simp only [RocheShell.domBand, Set.mem_ofPred_eq]
  exact ⟨fun h => h.1, fun hx => ⟨hx, S.Φ_bounds x hx⟩⟩

/-- Every subshell `domBand φ₁ φ₂` is a subset of `S.dom`. -/
theorem domBand_subset_dom (S : RocheShell) (φ₁ φ₂ : ℝ) : S.domBand φ₁ φ₂ ⊆ S.dom :=
  fun _ hx => hx.1

/-- Every subshell `domBand φ₁ φ₂` is open when `Φ_eff` is continuous on `S.dom`. -/
theorem isOpen_domBand (S : RocheShell) (φ₁ φ₂ : ℝ) : IsOpen (S.domBand φ₁ φ₂) := by
  have hcont : ContinuousOn S.Φ_eff S.dom := S.contDiff_Φ.continuousOn
  have h1 : IsOpen {x ∈ S.dom | φ₁ < S.Φ_eff x} :=
    hcont.isOpen_inter_preimage S.isOpen_dom isOpen_Ioi
  have h2 : IsOpen {x ∈ S.dom | S.Φ_eff x < φ₂} :=
    hcont.isOpen_inter_preimage S.isOpen_dom isOpen_Iio
  have heq : S.domBand φ₁ φ₂ = {x ∈ S.dom | φ₁ < S.Φ_eff x} ∩ {x ∈ S.dom | S.Φ_eff x < φ₂} := by
    ext x
    simp only [RocheShell.domBand, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact h1.inter h2

/-- Enclosed volume `V_int` is monotone non-decreasing on `[Φ₀, Φ_L]`. -/
theorem V_int_mono (S : RocheShell) {φ₁ φ₂ : ℝ}
    (h1 : S.Φ₀ ≤ φ₁) (h12 : φ₁ ≤ φ₂) (h2 : φ₂ ≤ S.Φ_L) :
    S.V_int φ₁ ≤ S.V_int φ₂ := by
  have hdiff := S.V_int_diff h1 h12 h2
  have hnn : 0 ≤ (volume {x ∈ S.dom | φ₁ < S.Φ_eff x ∧ S.Φ_eff x < φ₂}).toReal :=
    ENNReal.toReal_nonneg
  linarith

/-- On any regular level `Σ_φ`, the flux of `∇Φ_eff` equals `G_grav(φ)`. -/
theorem flux_grad_eq_G_grav (S : RocheShell) {φ : ℝ}
    (hreg : ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)), grad3 S.Φ_eff x ≠ 0) :
    ∫ x in S.surf φ, inner ℝ (grad3 S.Φ_eff x) (outwardNormal S.Φ_eff x) ∂(S.σ φ) = S.G_grav φ := by
  unfold RocheShell.G_grav
  refine integral_congr_ae ?_
  filter_upwards [hreg] with x hx
  exact inner_grad_outwardNormal hx

/-- **Lemma 1(2) (Exact Gauss's law on arbitrary oblate/tidal rotating equipotentials):**
For every `φ ∈ [Φ₀, Φ_L]` at which `∇Φ_eff ≠ 0` `σ_φ`-a.e. on `Σ_φ`,
`G_grav(φ) = 4π G M_p - 2 Ω² V_int(φ)`, non-increasing in `φ` and bounded above by
`G_max = 4π G M_p - 2 Ω² V_int(Φ₀) ≤ 4π G M_p`; at `Ω = 0`, `G_grav(φ) = 4π G M_p`. -/
theorem lemma_1_gauss_law (S : RocheShell)
    {φ : ℝ} (hφ : φ ∈ Set.Icc S.Φ₀ S.Φ_L)
    (hreg : ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)), grad3 S.Φ_eff x ≠ 0) :
    S.G_grav φ = 4 * Real.pi * S.G * S.M_p - 2 * S.Ω ^ 2 * S.V_int φ ∧
    S.G_grav φ ≤ S.G_max ∧
    S.G_max ≤ 4 * Real.pi * S.G * S.M_p := by
  have hG_eq : S.G_grav φ = 4 * Real.pi * S.G * S.M_p - 2 * S.Ω ^ 2 * S.V_int φ := by
    rcases eq_or_lt_of_le hφ.1 with rfl | hlt
    · rw [← flux_grad_eq_G_grav S hreg, S.gauss_law_base]
    · have hsub : S.domBand S.Φ₀ φ ⊆ S.dom := domBand_subset_dom S S.Φ₀ φ
      have hcd : ContDiffOn ℝ 1 (grad3 S.Φ_eff) (S.domBand S.Φ₀ φ) :=
        (contDiffOn_grad3_of_two S.isOpen_dom S.contDiff_Φ).mono hsub
      have hcont : ContinuousOn (grad3 S.Φ_eff) (closure (S.domBand S.Φ₀ φ)) :=
        S.continuousOn_grad_Φ.mono (closure_mono hsub)
      have hdiv_eq : ∀ x ∈ S.domBand S.Φ₀ φ, div3 (grad3 S.Φ_eff) x = -2 * S.Ω ^ 2 := by
        intro x hx
        rw [div3_grad3, S.laplacian_Φ x hx.1]
      have hfin : volume (S.domBand S.Φ₀ φ) < ⊤ :=
        lt_top_iff_ne_top.mpr (S.volume_band_ne_top le_rfl hlt.le hφ.2)
      have hdiv_int : IntegrableOn (div3 (grad3 S.Φ_eff)) (S.domBand S.Φ₀ φ) volume := by
        refine (integrableOn_const (C := -2 * S.Ω ^ 2) (hs := hfin.ne)).congr_fun ?_
          (isOpen_domBand S S.Φ₀ φ).measurableSet
        intro x hx
        exact (hdiv_eq x hx).symm
      have htr0 : IntegrableOn
          (fun x => inner ℝ (grad3 S.Φ_eff x) (outwardNormal S.Φ_eff x))
          (S.surf S.Φ₀) (S.σ S.Φ₀) := by
        refine (S.integrableOn_grad_Φ S.Φ₀ ⟨le_rfl, S.hΦ.le⟩).congr ?_
        filter_upwards [S.ae_regular_endpoints.1] with x hx
        exact (inner_grad_outwardNormal hx).symm
      have htrφ : IntegrableOn
          (fun x => inner ℝ (grad3 S.Φ_eff x) (outwardNormal S.Φ_eff x))
          (S.surf φ) (S.σ φ) := by
        refine (S.integrableOn_grad_Φ φ hφ).congr ?_
        filter_upwards [hreg] with x hx
        exact (inner_grad_outwardNormal hx).symm
      have hgg := S.gauss_green_band le_rfl hlt hφ.2 (grad3 S.Φ_eff) hcd hcont hdiv_int htr0 htrφ
      change ∫ x in S.domBand S.Φ₀ φ, div3 (grad3 S.Φ_eff) x = _ at hgg
      have hV := S.V_int_diff le_rfl hlt.le hφ.2
      change S.V_int φ - S.V_int S.Φ₀ = (volume (S.domBand S.Φ₀ φ)).toReal at hV
      have hlhs : ∫ x in S.domBand S.Φ₀ φ, div3 (grad3 S.Φ_eff) x =
          -2 * S.Ω ^ 2 * (S.V_int φ - S.V_int S.Φ₀) := by
        rw [setIntegral_congr_fun (isOpen_domBand S S.Φ₀ φ).measurableSet hdiv_eq,
          setIntegral_const, smul_eq_mul, Measure.real_def, ← hV]
        ring
      rw [hlhs, flux_grad_eq_G_grav S hreg, S.gauss_law_base] at hgg
      linarith
  refine ⟨hG_eq, ?_, ?_⟩
  · rw [hG_eq, RocheShell.G_max]
    have hv := V_int_mono S le_rfl hφ.1 hφ.2
    have hΩ2 : 0 ≤ S.Ω ^ 2 := sq_nonneg S.Ω
    nlinarith
  · rw [RocheShell.G_max]
    have hv0 := S.V_int_nonneg S.Φ₀ ⟨le_rfl, S.hΦ.le⟩
    have hΩ2 : 0 ≤ S.Ω ^ 2 := sq_nonneg S.Ω
    nlinarith

/-- **Lemma 1(3) (Divided-gradient coarea formula, Eq. (6)):**
Derived from Federer's weighted coarea formula (`S.coarea_weighted`) by setting
`g = f / ‖∇Φ_eff‖` and using `S.ae_grad_ne_zero`. -/
theorem lemma_1_coarea_div_grad (S : RocheShell)
    {φ₁ φ₂ : ℝ} (h1 : S.Φ₀ ≤ φ₁) (h12 : φ₁ ≤ φ₂) (h2 : φ₂ ≤ S.Φ_L)
    (f : Point3 → ℝ) (hf : IntegrableOn f (S.domBand φ₁ φ₂) volume) :
    (∀ᵐ φ ∂(volume.restrict (Set.Ioo φ₁ φ₂)),
      IntegrableOn (fun x => f x / ‖grad3 S.Φ_eff x‖) (S.surf φ) (S.σ φ)) ∧
    IntervalIntegrable (fun φ => ∫ x in S.surf φ, f x / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)) volume φ₁ φ₂ ∧
    ∫ x in S.domBand φ₁ φ₂, f x =
      ∫ φ in φ₁..φ₂, ∫ x in S.surf φ, f x / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ) := by
  have hae_band : ∀ᵐ x ∂(volume.restrict (S.domBand φ₁ φ₂)), grad3 S.Φ_eff x ≠ 0 :=
    ae_restrict_of_ae_restrict_of_subset (domBand_subset_dom S φ₁ φ₂) S.ae_grad_ne_zero
  have heq : (fun x => f x / ‖grad3 S.Φ_eff x‖ * ‖grad3 S.Φ_eff x‖) =ᵐ[volume.restrict (S.domBand φ₁ φ₂)] f := by
    filter_upwards [hae_band] with x hx
    exact div_mul_cancel₀ (f x) (norm_ne_zero_iff.mpr hx)
  have hg_int : IntegrableOn (fun x => (f x / ‖grad3 S.Φ_eff x‖) * ‖grad3 S.Φ_eff x‖)
      (S.domBand φ₁ φ₂) volume := hf.congr heq.symm
  have hcw := S.coarea_weighted h1 h12 h2 (fun x => f x / ‖grad3 S.Φ_eff x‖) hg_int
  refine ⟨hcw.1, hcw.2.1, ?_⟩
  rw [← integral_congr_ae heq]
  exact hcw.2.2

/-- **Lemma 2 (Exact equipotential mass conservation and energy-flux identity):**
For any steady 3D flow `F` on `S : RocheShell`, the mass flux `MdotAt φ = Mdot` is constant
on `[Φ₀, Φ_L]`, and `F_tot(φ) - F_tot(Φ₀) + Mdot * (φ - Φ₀) = ∫_{Φ₀}^φ Q̃ - ∫_{Φ₀}^φ C̃`. -/
theorem lemma_2_energy_flux (S : RocheShell) (F : SteadyFlow S)
    {φ : ℝ} (hφ : φ ∈ Set.Icc S.Φ₀ S.Φ_L) :
    F.MdotAt φ = F.Mdot ∧
    F.F_tot φ - F.F_tot S.Φ₀ + F.Mdot * (φ - S.Φ₀) =
      (∫ s in S.Φ₀..φ, F.Q_tilde s) - (∫ s in S.Φ₀..φ, F.C_tilde s) := by
  have hMdot_eq : F.MdotAt φ = F.Mdot := by
    unfold SteadyFlow.Mdot
    rcases eq_or_lt_of_le hφ.1 with rfl | hlt
    · rfl
    · have hsub : S.domBand S.Φ₀ φ ⊆ S.dom := domBand_subset_dom S S.Φ₀ φ
      have hdiv0 : ∀ x ∈ S.domBand S.Φ₀ φ, div3 (fun y => F.ρ y • F.u y) x = 0 :=
        fun x hx => F.mass_cons x hx.1
      have hdiv_int : IntegrableOn (div3 (fun y => F.ρ y • F.u y)) (S.domBand S.Φ₀ φ) volume :=
        (integrableOn_zero (μ := volume) (s := S.domBand S.Φ₀ φ)).congr_fun
          (fun x hx => (hdiv0 x hx).symm) (isOpen_domBand S S.Φ₀ φ).measurableSet
      have hgg := S.gauss_green_band le_rfl hlt hφ.2 (fun y => F.ρ y • F.u y)
        (F.hJm_cd.mono hsub) (F.hJm_cont.mono (closure_mono hsub)) hdiv_int
        (F.hJm_trace S.Φ₀ ⟨le_rfl, S.hΦ.le⟩) (F.hJm_trace φ hφ)
      change ∫ x in S.domBand S.Φ₀ φ, div3 (fun y => F.ρ y • F.u y) x = _ at hgg
      have hlhs : ∫ x in S.domBand S.Φ₀ φ, div3 (fun y => F.ρ y • F.u y) x = 0 := by
        rw [setIntegral_congr_fun (isOpen_domBand S S.Φ₀ φ).measurableSet hdiv0, integral_zero]
      have htr : ∀ ψ ∈ Set.Icc S.Φ₀ S.Φ_L,
          ∫ x in S.surf ψ, inner ℝ (F.ρ x • F.u x) (outwardNormal S.Φ_eff x) ∂(S.σ ψ) =
            F.MdotAt ψ := by
        intro ψ _
        unfold SteadyFlow.MdotAt SteadyFlow.u_n
        refine setIntegral_congr_fun (S.measurableSet_surf ψ ‹_›) fun x _ => ?_
        rw [inner_smul_left]
        simp
      rw [hlhs, htr φ hφ, htr S.Φ₀ ⟨le_rfl, S.hΦ.le⟩] at hgg
      linarith
  refine ⟨hMdot_eq, ?_⟩
  rcases eq_or_lt_of_le hφ.1 with rfl | hlt
  · simp
  · have hsub : S.domBand S.Φ₀ φ ⊆ S.dom := domBand_subset_dom S S.Φ₀ φ
    let JE : Point3 → Point3 := fun y =>
      (F.ρ y * ((1 / 2 : ℝ) * ‖F.u y‖ ^ 2 + F.h y + S.Φ_eff y)) • F.u y + F.q_nonadv y
    have hdiv_eq : ∀ x ∈ S.domBand S.Φ₀ φ, div3 JE x = F.Q_abs x - F.Λ_cool x :=
      fun x hx => F.energy_cons x hx.1
    have hQ_sub : IntegrableOn F.Q_abs (S.domBand S.Φ₀ φ) volume := F.hQ_int.mono_set hsub
    have hΛ_sub : IntegrableOn F.Λ_cool (S.domBand S.Φ₀ φ) volume := F.hΛ_int.mono_set hsub
    have hdiv_int : IntegrableOn (div3 JE) (S.domBand S.Φ₀ φ) volume :=
      (hQ_sub.sub hΛ_sub).congr_fun (fun x hx => (hdiv_eq x hx).symm)
        (isOpen_domBand S S.Φ₀ φ).measurableSet
    have hgg := S.gauss_green_band le_rfl hlt hφ.2 JE
      (F.hJE_cd.mono hsub) (F.hJE_cont.mono (closure_mono hsub)) hdiv_int
      (F.hJE_trace S.Φ₀ ⟨le_rfl, S.hΦ.le⟩) (F.hJE_trace φ hφ)
    change ∫ x in S.domBand S.Φ₀ φ, div3 JE x = _ at hgg
    have hcoQ := (lemma_1_coarea_div_grad S le_rfl hlt.le hφ.2 F.Q_abs hQ_sub).2.2
    have hcoΛ := (lemma_1_coarea_div_grad S le_rfl hlt.le hφ.2 F.Λ_cool hΛ_sub).2.2
    have hlhs : ∫ x in S.domBand S.Φ₀ φ, div3 JE x =
        (∫ s in S.Φ₀..φ, F.Q_tilde s) - (∫ s in S.Φ₀..φ, F.C_tilde s) := by
      rw [setIntegral_congr_fun (isOpen_domBand S S.Φ₀ φ).measurableSet hdiv_eq,
        integral_sub hQ_sub hΛ_sub, hcoQ, hcoΛ]
      rfl
    have hsurf_split : ∀ ψ ∈ Set.Icc S.Φ₀ S.Φ_L,
        ∫ x in S.surf ψ, inner ℝ (JE x) (outwardNormal S.Φ_eff x) ∂(S.σ ψ) =
          F.F_tot ψ + ψ * F.MdotAt ψ := by
      intro ψ hψ
      have hpt : ∀ x ∈ S.surf ψ,
          inner ℝ (JE x) (outwardNormal S.Φ_eff x) =
            (F.ρ x * F.u_n x * ((1 / 2 : ℝ) * ‖F.u x‖ ^ 2 + F.h x) +
              inner ℝ (F.q_nonadv x) (outwardNormal S.Φ_eff x)) +
            ψ * (F.ρ x * F.u_n x) := by
        intro x hx
        have hΦx : S.Φ_eff x = ψ := S.Φ_on_surf ψ hψ x hx
        simp only [JE, SteadyFlow.u_n, inner_add_left, inner_smul_left, RCLike.conj_to_real, hΦx]
        ring
      have hJm_ψ : IntegrableOn (fun x => ψ * (F.ρ x * F.u_n x)) (S.surf ψ) (S.σ ψ) := by
        have h0 : IntegrableOn (fun x => ψ * inner ℝ (F.ρ x • F.u x) (outwardNormal S.Φ_eff x))
            (S.surf ψ) (S.σ ψ) := (F.hJm_trace ψ hψ).const_mul ψ
        refine h0.congr_fun (fun x _ => ?_) (S.measurableSet_surf ψ hψ)
        simp only [SteadyFlow.u_n, inner_smul_left, RCLike.conj_to_real]
      have hFtot_ψ : IntegrableOn
          (fun x => F.ρ x * F.u_n x * ((1 / 2 : ℝ) * ‖F.u x‖ ^ 2 + F.h x) +
            inner ℝ (F.q_nonadv x) (outwardNormal S.Φ_eff x))
          (S.surf ψ) (S.σ ψ) := by
        have hdiff := (F.hJE_trace ψ hψ).sub hJm_ψ
        refine hdiff.congr_fun (fun x hx => ?_) (S.measurableSet_surf ψ hψ)
        have h1 := hpt x hx
        simp only [Pi.sub_apply, JE] at h1 ⊢
        linarith
      rw [setIntegral_congr_fun (S.measurableSet_surf ψ hψ) hpt,
        integral_add hFtot_ψ hJm_ψ, integral_const_mul]
      rfl
    rw [hlhs, hsurf_split φ hφ, hsurf_split S.Φ₀ ⟨le_rfl, S.hΦ.le⟩, hMdot_eq] at hgg
    unfold SteadyFlow.Mdot at *
    linarith

end AtmosphericEscape.Proofs

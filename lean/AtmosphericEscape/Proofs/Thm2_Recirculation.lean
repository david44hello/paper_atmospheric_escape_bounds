-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AtmosphericEscape.Defs.Basic
public import AtmosphericEscape.Proofs.Core
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Theorem 2: 3D Arbitrary-Recirculation and Partial-Ionization Recombination Laws

Proves:
- `thm_2a_averaged_quadratic_law`: Abstract averaged integration step taking the averaged budget
  `hBudget`, shellwise Cauchy–Schwarz floor `hCS`, and integrability/positivity hypotheses.
- `thm_2a_steady_recirculation`: Steady 3D arbitrary-recirculation quadratic bound, closed-form
  root bound, and strict high-irradiance Murray–Clay ceiling on a `RocheShell` without sign
  restrictions on `u_n` or `F_nonadv`.
- `thm_2a_fatou_time_average`: Abstract Fatou integration step taking finite-time budgets `hBudget`,
  budget convergence `hB_lim`, a.e. pointwise `liminf` floor `hLiminf`, and integrability `hL_int`.
- `thm_2b_partial_ionization_recombination`: Steady 3D Owen–Alvarez net ion-flux photon limit and
  post-ionization-front recombination bound on a `RocheShell` and `IonFlow`.
-/

@[expose] public section

namespace AtmosphericEscape.Proofs

open MeasureTheory Filter Topology AtmosphericEscape.Examples

/-- Elementary surface Cauchy–Schwarz on a measure `μ`:
if `f ≥ 0`, `g` real, `w > 0` `μ`-a.e., with `f²/w`, `g² w`, and `f * g` integrable, then
`(∫ f * g dμ)² ≤ (∫ f² / w dμ) * (∫ g² * w dμ)`. -/
lemma weighted_cauchy_schwarz {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g w : α → ℝ}
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x)
    (hf_sq : Integrable (fun x => (f x) ^ 2 / w x) μ)
    (hg_sq : Integrable (fun x => (g x) ^ 2 * w x) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤
      (∫ x, (f x) ^ 2 / w x ∂μ) * (∫ x, (g x) ^ 2 * w x ∂μ) := by
  set A := ∫ x, (f x) ^ 2 / w x ∂μ
  set B := ∫ x, f x * g x ∂μ
  set C := ∫ x, (g x) ^ 2 * w x ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    intro t
    have hpt : ∀ᵐ x ∂μ,
        0 ≤ (f x / Real.sqrt (w x) - t * (g x * Real.sqrt (w x))) ^ 2 ∧
        (f x / Real.sqrt (w x) - t * (g x * Real.sqrt (w x))) ^ 2 =
          (f x) ^ 2 / w x - 2 * t * (f x * g x) + t ^ 2 * ((g x) ^ 2 * w x) := by
      filter_upwards [hw_pos] with x hwx
      refine ⟨sq_nonneg _, ?_⟩
      have hsq : Real.sqrt (w x) ^ 2 = w x := Real.sq_sqrt hwx.le
      have hne : Real.sqrt (w x) ≠ 0 := (Real.sqrt_pos.mpr hwx).ne'
      field_simp [hne]
      rw [hsq]
      ring
    have hint1 : Integrable (fun x => (f x) ^ 2 / w x - 2 * t * (f x * g x)) μ :=
      hf_sq.sub (hfg.const_mul (2 * t))
    have hint2 : Integrable (fun x => t ^ 2 * ((g x) ^ 2 * w x)) μ :=
      hg_sq.const_mul (t ^ 2)
    have hnn : 0 ≤ ∫ x, ((f x) ^ 2 / w x - 2 * t * (f x * g x) + t ^ 2 * ((g x) ^ 2 * w x)) ∂μ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hpt] with x ⟨h1, h2⟩
      change 0 ≤ f x ^ 2 / w x - 2 * t * (f x * g x) + t ^ 2 * (g x ^ 2 * w x)
      linarith
    rw [integral_add hint1 hint2, integral_sub hf_sq (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hC_nn : 0 ≤ C := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hw_pos] with x hwx
    exact mul_nonneg (sq_nonneg _) hwx.le
  rcases eq_or_lt_of_le hC_nn with hC0 | hC_pos
  · have hlin : ∀ t : ℝ, 0 ≤ A - 2 * t * B := by
      intro t
      have := hquad t
      rw [← hC0] at this
      linarith
    have hB0 : B = 0 := by
      by_contra hne
      have := hlin ((A + 1) / (2 * B))
      have heq : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hne]
      linarith
    rw [hB0, zero_pow (by norm_num), ← hC0, mul_zero]
  · have hmin := hquad (B / C)
    have heq : A - 2 * (B / C) * B + (B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
      field_simp [hC_pos.ne']
      ring
    rw [heq, div_nonneg_iff] at hmin
    rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

/-- **Theorem 2(a) (Abstract averaged integration step):**
Assuming `Φ₀ < Φ_L`, `G, M_p, Λ₀ > 0`, `meanMdot ≥ 0`, the averaged global budget
`hBudget : meanMdot * ΔΦ + ∫_{Φ₀}^{Φ_L} C_bar(φ) dφ ≤ meanEin`, interval-integrable `C_bar`
and inverse weight, positive denominator a.e., and the shellwise Cauchy–Schwarz cooling floor
`hCS : C_bar(φ) ≥ Λ₀ * meanMdot² / (G_grav(φ) * u_rms²(φ))` a.e., proves the quadratic bound. -/
theorem thm_2a_averaged_quadratic_law
    {Φ₀ Φ_L G M_p Λ₀ meanMdot meanEin : ℝ}
    {C_bar G_grav uRmsSq : ℝ → ℝ}
    (hΦ : Φ₀ < Φ_L) (hG : 0 < G) (hMp : 0 < M_p) (hΛ₀ : 0 < Λ₀)
    (_hMdot : 0 ≤ meanMdot)
    (hBudget : meanMdot * (Φ_L - Φ₀) + ∫ φ in Φ₀..Φ_L, C_bar φ ≤ meanEin)
    (hC_int : IntervalIntegrable C_bar volume Φ₀ Φ_L)
    (hCS : ∀ᵐ φ ∂(volume.restrict (Set.Ioo Φ₀ Φ_L)),
      Λ₀ * meanMdot ^ 2 / (G_grav φ * uRmsSq φ) ≤ C_bar φ)
    (_hDenPos : ∀ᵐ φ ∂(volume.restrict (Set.Ioo Φ₀ Φ_L)), 0 < G_grav φ * uRmsSq φ)
    (hInvInt : IntervalIntegrable
      (fun φ => (4 * Real.pi * G * M_p) / (G_grav φ * uRmsSq φ)) volume Φ₀ Φ_L) :
    let dPhi := Φ_L - Φ₀
    let invUeffSq := dPhi⁻¹ * ∫ φ in Φ₀..Φ_L, (4 * Real.pi * G * M_p) / (G_grav φ * uRmsSq φ)
    meanMdot * dPhi + (Λ₀ * dPhi * invUeffSq / (4 * Real.pi * G * M_p)) * meanMdot ^ 2 ≤
      meanEin := by
  intro dPhi invUeffSq
  have hpi : 0 < 4 * Real.pi * G * M_p := by have := Real.pi_pos; positivity
  have hdPhi : 0 < dPhi := by simp only [dPhi]; linarith
  let c := Λ₀ * meanMdot ^ 2 / (4 * Real.pi * G * M_p)
  have hle_ae : ∀ᵐ φ ∂(volume.restrict (Set.Ioc Φ₀ Φ_L)),
      c * ((4 * Real.pi * G * M_p) / (G_grav φ * uRmsSq φ)) ≤ C_bar φ := by
    have hIoo : volume.restrict (Set.Ioc Φ₀ Φ_L) = volume.restrict (Set.Ioo Φ₀ Φ_L) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [hIoo]
    filter_upwards [hCS] with φ hφ
    have hEq : c * ((4 * Real.pi * G * M_p) / (G_grav φ * uRmsSq φ)) =
        Λ₀ * meanMdot ^ 2 / (G_grav φ * uRmsSq φ) := by
      simp only [c]
      field_simp [hpi.ne']
    rw [hEq]
    exact hφ
  have hint_le : ∫ φ in Φ₀..Φ_L, c * ((4 * Real.pi * G * M_p) / (G_grav φ * uRmsSq φ)) ≤
      ∫ φ in Φ₀..Φ_L, C_bar φ := by
    rw [intervalIntegral.integral_of_le hΦ.le, intervalIntegral.integral_of_le hΦ.le]
    exact integral_mono_ae ((hInvInt.const_mul c).1) hC_int.1 hle_ae
  rw [intervalIntegral.integral_const_mul] at hint_le
  have hsimp : (Λ₀ * dPhi * invUeffSq / (4 * Real.pi * G * M_p)) * meanMdot ^ 2 =
      c * ∫ φ in Φ₀..Φ_L, (4 * Real.pi * G * M_p) / (G_grav φ * uRmsSq φ) := by
    simp only [invUeffSq, c]
    field_simp [hpi.ne', hdPhi.ne']
  rw [hsimp]
  linarith

/-- **Theorem 2(a) (Steady 3D arbitrary-recirculation recombination law):**
Removing all sign restrictions on `u_n` and `F_nonadv`, under `G_grav(Φ_L) > 0`, `Λ₀ > 0`,
`Λ_cool ≥ Λ₀ ρ²`, `Mdot ≥ 0`, `F_tot(Φ_L) ≥ 0`, and positive finite `invUeffSq = 1 / u_eff²`,
proves the quadratic bound, closed-form root bound, and strict high-irradiance Murray–Clay ceiling. -/
theorem thm_2a_steady_recirculation (S : RocheShell) (F : SteadyFlow S)
    {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀)
    (hG_pos : 0 < S.G_grav S.Φ_L)
    (hMdot : 0 ≤ F.Mdot)
    (hExit : 0 ≤ F.F_tot S.Φ_L)
    (hcool : ∀ x ∈ S.dom, Λ₀ * (F.ρ x) ^ 2 ≤ F.Λ_cool x)
    (hUnSq_int : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)),
      IntegrableOn (fun x => (F.u_n x) ^ 2 * ‖grad3 S.Φ_eff x‖) (S.surf φ) (S.σ φ))
    (hUrms_pos : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)), 0 < F.uRmsSq φ)
    (hInvInt : IntervalIntegrable
      (fun φ => (4 * Real.pi * S.G * S.M_p) / (S.G_grav φ * F.uRmsSq φ)) volume S.Φ₀ S.Φ_L)
    (hInvPos : 0 < F.invUeffSq) :
    F.Mdot * S.dPhi +
      (Λ₀ * S.dPhi * F.invUeffSq / (4 * Real.pi * S.G * S.M_p)) * F.Mdot ^ 2 ≤ F.E_in ∧
    (0 ≤ F.E_in →
      F.Mdot ≤ 2 * F.E_in /
        (S.dPhi * (1 + Real.sqrt
          (1 + Λ₀ * F.E_in * F.invUeffSq / (Real.pi * S.G * S.M_p * S.dPhi))))) ∧
    (0 < F.Mdot → 0 < F.E_in →
      F.Mdot < Real.sqrt (4 * Real.pi * S.G * S.M_p / (Λ₀ * S.dPhi * F.invUeffSq)) *
        Real.sqrt F.E_in) := by
  have hcoQ := lemma_1_coarea_div_grad S le_rfl S.hΦ.le le_rfl F.Q_abs
    (by rw [domBand_eq_dom]; exact F.hQ_int)
  have hcoΛ := lemma_1_coarea_div_grad S le_rfl S.hΦ.le le_rfl F.Λ_cool
    (by rw [domBand_eq_dom]; exact F.hΛ_int)
  have h2L := (lemma_2_energy_flux S F ⟨S.hΦ.le, le_rfl⟩).2
  have hBudget : F.Mdot * (S.Φ_L - S.Φ₀) + ∫ φ in S.Φ₀..S.Φ_L, F.C_tilde φ ≤ F.E_in := by
    have hQeq : ∫ s in S.Φ₀..S.Φ_L, F.Q_tilde s = F.P_XUV := by
      have := hcoQ.2.2; rw [domBand_eq_dom] at this; exact this.symm
    unfold SteadyFlow.E_in
    linarith
  have hGL_law := lemma_1_gauss_law S ⟨S.hΦ.le, le_rfl⟩ S.ae_regular_endpoints.2
  have hG_pos_ae : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)), 0 < S.G_grav φ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, S.ae_regular] with φ hφ hreg
    have hGφ := (lemma_1_gauss_law S ⟨hφ.1.le, hφ.2.le⟩ hreg).1
    have hV := V_int_mono S hφ.1.le hφ.2.le le_rfl
    have hΩ2 : 0 ≤ S.Ω ^ 2 := sq_nonneg S.Ω
    nlinarith [hGφ, hGL_law.1, hG_pos]
  have hDenPos : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)), 0 < S.G_grav φ * F.uRmsSq φ := by
    filter_upwards [hG_pos_ae, hUrms_pos] with φ h1 h2
    exact mul_pos h1 h2
  have hCS : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)),
      Λ₀ * F.Mdot ^ 2 / (S.G_grav φ * F.uRmsSq φ) ≤ F.C_tilde φ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, S.ae_regular, hcoΛ.1, hUnSq_int,
      hG_pos_ae, hUrms_pos] with φ hφ hreg hΛφ hUnφ hGφ hUφ
    have hφIcc : φ ∈ Set.Icc S.Φ₀ S.Φ_L := ⟨hφ.1.le, hφ.2.le⟩
    have hMφ : F.MdotAt φ = F.Mdot := (lemma_2_energy_flux S F hφIcc).1
    have hfg_int : Integrable (fun x => F.ρ x * F.u_n x) ((S.σ φ).restrict (S.surf φ)) := by
      refine (F.hJm_trace φ hφIcc).congr_fun (fun x _ => ?_) (S.measurableSet_surf φ hφIcc)
      simp only [SteadyFlow.u_n, inner_smul_left, RCLike.conj_to_real]
    have hgrad_meas : AEStronglyMeasurable (fun x => ‖grad3 S.Φ_eff x‖)
        ((S.σ φ).restrict (S.surf φ)) :=
      (S.continuousOn_grad_Φ.mono (S.surf_sub_closure φ hφIcc)).norm.aestronglyMeasurable
        (S.measurableSet_surf φ hφIcc)
    have hρsq_meas : AEStronglyMeasurable (fun x => (F.ρ x) ^ 2 / ‖grad3 S.Φ_eff x‖)
        ((S.σ φ).restrict (S.surf φ)) :=
      ((F.hρ_meas.pow_const 2).aemeasurable.div hgrad_meas.aemeasurable).aestronglyMeasurable
    have hρsq_le : ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)),
        ‖(F.ρ x) ^ 2 / ‖grad3 S.Φ_eff x‖‖ ≤ (F.Λ_cool x / ‖grad3 S.Φ_eff x‖) / Λ₀ := by
      filter_upwards [ae_restrict_mem (S.measurableSet_surf φ hφIcc)] with x hx
      have hdom : x ∈ S.dom := S.surf_interior_sub φ hφ hx
      have h1 : (F.ρ x) ^ 2 ≤ F.Λ_cool x / Λ₀ := (le_div_iff₀ hΛ₀).mpr (by linarith [hcool x hdom])
      have hnn : 0 ≤ (F.ρ x) ^ 2 / ‖grad3 S.Φ_eff x‖ := div_nonneg (sq_nonneg _) (norm_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      have hcomm : (F.Λ_cool x / ‖grad3 S.Φ_eff x‖) / Λ₀ = (F.Λ_cool x / Λ₀) / ‖grad3 S.Φ_eff x‖ := by
        ring
      rw [hcomm]
      exact div_le_div_of_nonneg_right h1 (norm_nonneg _)
    have hρsq_int : Integrable (fun x => (F.ρ x) ^ 2 / ‖grad3 S.Φ_eff x‖)
        ((S.σ φ).restrict (S.surf φ)) :=
      (hΛφ.div_const Λ₀).mono' hρsq_meas hρsq_le
    have hw_pos : ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)), 0 < ‖grad3 S.Φ_eff x‖ := by
      filter_upwards [hreg] with x hx
      exact norm_pos_iff.mpr hx
    have hcs := weighted_cauchy_schwarz hw_pos hρsq_int hUnφ hfg_int
    change (F.MdotAt φ) ^ 2 ≤
      (∫ x in S.surf φ, (F.ρ x) ^ 2 / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)) *
      (∫ x in S.surf φ, (F.u_n x) ^ 2 * ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)) at hcs
    rw [hMφ] at hcs
    have hcool_int : (∫ x in S.surf φ, (F.ρ x) ^ 2 / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)) ≤
        F.C_tilde φ / Λ₀ := by
      have hle_pt : (fun x => (F.ρ x) ^ 2 / ‖grad3 S.Φ_eff x‖) ≤ᵐ[(S.σ φ).restrict (S.surf φ)]
          fun x => (F.Λ_cool x / ‖grad3 S.Φ_eff x‖) / Λ₀ := by
        filter_upwards [hρsq_le] with x hx
        have hnn : 0 ≤ F.ρ x ^ 2 / ‖grad3 S.Φ_eff x‖ := div_nonneg (sq_nonneg _) (norm_nonneg _)
        rwa [Real.norm_of_nonneg hnn] at hx
      calc ∫ x in S.surf φ, (F.ρ x) ^ 2 / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)
          ≤ ∫ x in S.surf φ, (F.Λ_cool x / ‖grad3 S.Φ_eff x‖) / Λ₀ ∂(S.σ φ) :=
            integral_mono_ae hρsq_int (hΛφ.div_const Λ₀) hle_pt
        _ = F.C_tilde φ / Λ₀ := by rw [integral_div]; rfl
    have hUeq : ∫ x in S.surf φ, (F.u_n x) ^ 2 * ‖grad3 S.Φ_eff x‖ ∂(S.σ φ) =
        S.G_grav φ * F.uRmsSq φ := by
      unfold SteadyFlow.uRmsSq
      field_simp [hGφ.ne']
    rw [hUeq] at hcs
    have hprod_pos : 0 < S.G_grav φ * F.uRmsSq φ := mul_pos hGφ hUφ
    have h1 : F.Mdot ^ 2 ≤ (F.C_tilde φ / Λ₀) * (S.G_grav φ * F.uRmsSq φ) :=
      le_trans hcs (mul_le_mul_of_nonneg_right hcool_int hprod_pos.le)
    rw [div_le_iff₀ hprod_pos]
    have h2 := mul_le_mul_of_nonneg_left h1 hΛ₀.le
    have h3 : Λ₀ * (F.C_tilde φ / Λ₀ * (S.G_grav φ * F.uRmsSq φ)) =
        F.C_tilde φ * (S.G_grav φ * F.uRmsSq φ) := by field_simp [hΛ₀.ne']
    linarith
  have hquad := thm_2a_averaged_quadratic_law S.hΦ S.hG S.hMp hΛ₀ hMdot hBudget hcoΛ.2.1 hCS
    hDenPos hInvInt
  change F.Mdot * S.dPhi +
      (Λ₀ * S.dPhi * F.invUeffSq / (4 * Real.pi * S.G * S.M_p)) * F.Mdot ^ 2 ≤ F.E_in at hquad
  have hpi : 0 < 4 * Real.pi * S.G * S.M_p := by have := Real.pi_pos; have := S.hG; have := S.hMp; positivity
  have hdPhi : 0 < S.dPhi := by unfold RocheShell.dPhi; linarith [S.hΦ]
  set a := Λ₀ * S.dPhi * F.invUeffSq / (4 * Real.pi * S.G * S.M_p) with ha_def
  have ha_pos : 0 < a := by positivity
  refine ⟨hquad, fun hEin_nn => ?_, fun hM_pos hEin_pos => ?_⟩
  · set X := Λ₀ * F.E_in * F.invUeffSq / (Real.pi * S.G * S.M_p * S.dPhi) with hX_def
    have hX_nn : 0 ≤ X := by have := Real.pi_pos; have := S.hG; have := S.hMp; positivity
    have hX_eq : X = 4 * a * F.E_in / S.dPhi ^ 2 := by
      simp only [hX_def, ha_def]
      field_simp [hpi.ne', hdPhi.ne', Real.pi_pos.ne', S.hG.ne', S.hMp.ne']
    have hsq_le : (2 * a * F.Mdot + S.dPhi) ^ 2 ≤ S.dPhi ^ 2 * (1 + X) := by
      rw [hX_eq]
      have h1 : S.dPhi ^ 2 * (1 + 4 * a * F.E_in / S.dPhi ^ 2) = S.dPhi ^ 2 + 4 * a * F.E_in := by
        field_simp [hdPhi.ne']
      rw [h1]
      nlinarith [hquad]
    have hlin_le : 2 * a * F.Mdot + S.dPhi ≤ S.dPhi * Real.sqrt (1 + X) := by
      have h1 := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (sq_nonneg S.dPhi),
        Real.sqrt_sq hdPhi.le] at h1
      exact h1
    have hden_pos : 0 < S.dPhi * (1 + Real.sqrt (1 + X)) := by positivity
    rw [le_div_iff₀ hden_pos]
    have hdiff : (Real.sqrt (1 + X) - 1) * (1 + Real.sqrt (1 + X)) = X := by
      have hsq : Real.sqrt (1 + X) ^ 2 = 1 + X := Real.sq_sqrt (by linarith)
      nlinarith [hsq]
    have hmul : 2 * a * F.Mdot * (1 + Real.sqrt (1 + X)) ≤ S.dPhi * X := by
      have h1 : 2 * a * F.Mdot ≤ S.dPhi * (Real.sqrt (1 + X) - 1) := by linarith
      calc 2 * a * F.Mdot * (1 + Real.sqrt (1 + X))
          ≤ S.dPhi * (Real.sqrt (1 + X) - 1) * (1 + Real.sqrt (1 + X)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = S.dPhi * X := by rw [mul_assoc, hdiff]
    have hS : S.dPhi * X = 4 * a * F.E_in / S.dPhi := by
      rw [hX_eq]; field_simp [hdPhi.ne']
    rw [hS] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul hdPhi.le
    have hsimp : 4 * a * F.E_in / S.dPhi * S.dPhi = 4 * a * F.E_in := by field_simp [hdPhi.ne']
    rw [hsimp] at hmul2
    nlinarith [ha_pos]
  · have hlt : a * F.Mdot ^ 2 < F.E_in := by nlinarith [mul_pos hM_pos hdPhi]
    have hlt2 : F.Mdot ^ 2 < (4 * Real.pi * S.G * S.M_p / (Λ₀ * S.dPhi * F.invUeffSq)) * F.E_in := by
      have h1 : a⁻¹ = 4 * Real.pi * S.G * S.M_p / (Λ₀ * S.dPhi * F.invUeffSq) := by
        rw [ha_def, inv_div]
      rw [← h1]
      have := mul_lt_mul_of_pos_left hlt (inv_pos.mpr ha_pos)
      rwa [inv_mul_cancel_left₀ ha_pos.ne'] at this
    calc F.Mdot = Real.sqrt (F.Mdot ^ 2) := (Real.sqrt_sq hM_pos.le).symm
      _ < Real.sqrt ((4 * Real.pi * S.G * S.M_p / (Λ₀ * S.dPhi * F.invUeffSq)) * F.E_in) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) hlt2
      _ = Real.sqrt (4 * Real.pi * S.G * S.M_p / (Λ₀ * S.dPhi * F.invUeffSq)) * Real.sqrt F.E_in :=
          Real.sqrt_mul (by positivity) F.E_in

/-- **Theorem 2(a)(iii) (Abstract Fatou integration step):**
Assuming `Φ₀ ≤ Φ_L`, non-negative measurable interval-integrable `C_seq n`, non-negative
interval-integrable `L`, finite-time budgets `hBudget : ∫_{Φ₀}^{Φ_L} C_seq n ≤ B_seq n`,
convergence `hB_lim : B_seq → B`, and a.e. pointwise floor `hLiminf : L(φ) ≤ liminf C_seq n φ`,
proves `∫_{Φ₀}^{Φ_L} L(φ) dφ ≤ B` via Fatou's lemma. -/
theorem thm_2a_fatou_time_average
    {Φ₀ Φ_L B : ℝ} {C_seq : ℕ → ℝ → ℝ} {B_seq : ℕ → ℝ} {L : ℝ → ℝ}
    (hΦ : Φ₀ ≤ Φ_L)
    (hC_nonneg : ∀ n φ, 0 ≤ C_seq n φ)
    (hC_meas : ∀ n, Measurable (C_seq n))
    (hC_int : ∀ n, IntervalIntegrable (C_seq n) volume Φ₀ Φ_L)
    (hL_nonneg : ∀ φ, 0 ≤ L φ)
    (hL_int : IntervalIntegrable L volume Φ₀ Φ_L)
    (hBudget : ∀ n, ∫ φ in Φ₀..Φ_L, C_seq n φ ≤ B_seq n)
    (hB_lim : Tendsto B_seq atTop (𝓝 B))
    (hLiminf : ∀ᵐ φ ∂(volume.restrict (Set.Ioo Φ₀ Φ_L)),
      ENNReal.ofReal (L φ) ≤ liminf (fun n => ENNReal.ofReal (C_seq n φ)) atTop) :
    ∫ φ in Φ₀..Φ_L, L φ ≤ B := by
  let μ := volume.restrict (Set.Ioo Φ₀ Φ_L)
  have hIoo : volume.restrict (Set.Ioc Φ₀ Φ_L) = μ :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  have hL_int_μ : Integrable L μ := by
    have h1 : Integrable L (volume.restrict (Set.Ioc Φ₀ Φ_L)) := hL_int.1
    rwa [hIoo] at h1
  have hC_int_μ : ∀ n, Integrable (C_seq n) μ := fun n => by
    have h1 : Integrable (C_seq n) (volume.restrict (Set.Ioc Φ₀ Φ_L)) := (hC_int n).1
    rwa [hIoo] at h1
  have hL_eq : ENNReal.ofReal (∫ φ in Φ₀..Φ_L, L φ) = ∫⁻ φ, ENNReal.ofReal (L φ) ∂μ := by
    rw [intervalIntegral.integral_of_le hΦ, hIoo]
    exact ofReal_integral_eq_lintegral_ofReal hL_int_μ (ae_of_all _ hL_nonneg)
  have hC_eq : ∀ n, ENNReal.ofReal (∫ φ in Φ₀..Φ_L, C_seq n φ) =
      ∫⁻ φ, ENNReal.ofReal (C_seq n φ) ∂μ := by
    intro n
    rw [intervalIntegral.integral_of_le hΦ, hIoo]
    exact ofReal_integral_eq_lintegral_ofReal (hC_int_μ n) (ae_of_all _ (hC_nonneg n))
  have hle1 : ∫⁻ φ, ENNReal.ofReal (L φ) ∂μ ≤
      ∫⁻ φ, liminf (fun n => ENNReal.ofReal (C_seq n φ)) atTop ∂μ :=
    lintegral_mono_ae hLiminf
  have hle2 : ∫⁻ φ, liminf (fun n => ENNReal.ofReal (C_seq n φ)) atTop ∂μ ≤
      liminf (fun n => ∫⁻ φ, ENNReal.ofReal (C_seq n φ) ∂μ) atTop :=
    lintegral_liminf_le (fun n => (hC_meas n).ennreal_ofReal)
  have hle3 : liminf (fun n => ∫⁻ φ, ENNReal.ofReal (C_seq n φ) ∂μ) atTop ≤
      ENNReal.ofReal B := by
    have hB_enn : Tendsto (fun n => ENNReal.ofReal (B_seq n)) atTop (𝓝 (ENNReal.ofReal B)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB_lim
    have hle_seq : ∀ n, ∫⁻ φ, ENNReal.ofReal (C_seq n φ) ∂μ ≤ ENNReal.ofReal (B_seq n) := by
      intro n
      rw [← hC_eq n]
      exact ENNReal.ofReal_le_ofReal (hBudget n)
    calc liminf (fun n => ∫⁻ φ, ENNReal.ofReal (C_seq n φ) ∂μ) atTop
        ≤ liminf (fun n => ENNReal.ofReal (B_seq n)) atTop :=
          liminf_le_liminf (Eventually.of_forall hle_seq)
      _ = ENNReal.ofReal B := hB_enn.liminf_eq
  have hall : ENNReal.ofReal (∫ φ in Φ₀..Φ_L, L φ) ≤ ENNReal.ofReal B := by
    rw [hL_eq]; exact le_trans (le_trans hle1 hle2) hle3
  have hB_nn : 0 ≤ B := by
    have h0 : ∀ n, 0 ≤ B_seq n := fun n =>
      le_trans (intervalIntegral.integral_nonneg hΦ (fun φ _ => hC_nonneg n φ)) (hBudget n)
    exact ge_of_tendsto' hB_lim h0
  exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hall

/-- **Theorem 2(b) (3D Owen–Alvarez photon limit and post-ionization-front recombination law):** -/
theorem thm_2b_partial_ionization_recombination (S : RocheShell) (I : IonFlow S)
    {α_min Φ_ion : ℝ}
    (hα_pos : 0 < α_min)
    (hα_lb : ∀ x ∈ S.dom, α_min ≤ I.α_B x)
    (hG_pos : 0 < S.G_grav S.Φ_L)
    (hNesc : 0 ≤ I.NdotAt S.Φ_L)
    (hΦion_lo : S.Φ₀ ≤ Φ_ion)
    (hΦion_hi : Φ_ion < S.Φ_L)
    (hOrder : ∀ᵐ φ ∂(volume.restrict (Set.Ioo Φ_ion S.Φ_L)), I.NdotAt S.Φ_L ≤ I.NdotAt φ)
    (hUnSq_int : ∀ᵐ φ ∂(volume.restrict (Set.Ioo Φ_ion S.Φ_L)),
      IntegrableOn (fun x => (inner ℝ (I.u x) (outwardNormal S.Φ_eff x)) ^ 2 * ‖grad3 S.Φ_eff x‖)
        (S.surf φ) (S.σ φ))
    (hUrms_pos : ∀ᵐ φ ∂(volume.restrict (Set.Ioo Φ_ion S.Φ_L)), 0 < I.uRmsSq φ)
    (hInvInt : IntervalIntegrable
      (fun φ => (4 * Real.pi * S.G * S.M_p) / (S.G_grav φ * I.uRmsSq φ)) volume Φ_ion S.Φ_L) :
    I.NdotAt S.Φ_L - I.NdotAt S.Φ₀ ≤ I.N_phot ∧
    I.NdotAt S.Φ_L +
      (α_min * (S.Φ_L - Φ_ion) * I.invUeffPlusSq Φ_ion / (4 * Real.pi * S.G * S.M_p)) *
        (I.NdotAt S.Φ_L) ^ 2 ≤ I.N_phot + I.NdotAt S.Φ₀ := by
  -- 1. Divergence theorem on `S.domBand S.Φ₀ S.Φ_L = S.dom`:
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
  have hbal : I.NdotAt S.Φ_L - I.NdotAt S.Φ₀ + ∫ x in S.dom, I.α_B x * (I.n_ion x) ^ 2 = I.N_phot := by
    rw [hlhs, htr S.Φ_L ⟨S.hΦ.le, le_rfl⟩, htr S.Φ₀ ⟨le_rfl, S.hΦ.le⟩] at hgg
    linarith
  have hrec_nn : 0 ≤ ∫ x in S.dom, I.α_B x * (I.n_ion x) ^ 2 :=
    setIntegral_nonneg S.isOpen_dom.measurableSet fun x hx =>
      mul_nonneg (le_trans hα_pos.le (hα_lb x hx)) (sq_nonneg _)
  refine ⟨by linarith, ?_⟩
  -- 2. Restrict recombination integral to upper band `[Φ_ion, Φ_L]` and apply coarea + CS.
  have hband_sub : S.domBand Φ_ion S.Φ_L ⊆ S.dom := domBand_subset_dom S Φ_ion S.Φ_L
  have hrec_band_le : ∫ x in S.domBand Φ_ion S.Φ_L, I.α_B x * (I.n_ion x) ^ 2 ≤
      ∫ x in S.dom, I.α_B x * (I.n_ion x) ^ 2 :=
    setIntegral_mono_set I.hRecomb_int
      (ae_restrict_of_forall_mem S.isOpen_dom.measurableSet fun x hx =>
        mul_nonneg (le_trans hα_pos.le (hα_lb x hx)) (sq_nonneg _))
      (ae_of_all _ fun x hx => hband_sub hx)
  have hco := lemma_1_coarea_div_grad S hΦion_lo hΦion_hi.le le_rfl
    (fun x => I.α_B x * (I.n_ion x) ^ 2) (I.hRecomb_int.mono_set hband_sub)
  have hGL_law := lemma_1_gauss_law S ⟨S.hΦ.le, le_rfl⟩ S.ae_regular_endpoints.2
  have hreg_sub : ∀ᵐ φ ∂(volume.restrict (Set.Ioo Φ_ion S.Φ_L)),
      ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)), grad3 S.Φ_eff x ≠ 0 :=
    ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left hΦion_lo) S.ae_regular
  have hG_pos_ae : ∀ᵐ φ ∂(volume.restrict (Set.Ioo Φ_ion S.Φ_L)), 0 < S.G_grav φ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hreg_sub] with φ hφ hreg
    have hφIcc : φ ∈ Set.Icc S.Φ₀ S.Φ_L := ⟨le_trans hΦion_lo hφ.1.le, hφ.2.le⟩
    have hGφ := (lemma_1_gauss_law S hφIcc hreg).1
    have hV := V_int_mono S hφIcc.1 hφ.2.le le_rfl
    have hΩ2 : 0 ≤ S.Ω ^ 2 := sq_nonneg S.Ω
    nlinarith [hGφ, hGL_law.1, hG_pos]
  have hCS_ion : ∀ᵐ φ ∂(volume.restrict (Set.Ioo Φ_ion S.Φ_L)),
      α_min * (I.NdotAt S.Φ_L) ^ 2 / (S.G_grav φ * I.uRmsSq φ) ≤
        ∫ x in S.surf φ, I.α_B x * (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hreg_sub, hco.1, hOrder,
      hUnSq_int, hG_pos_ae, hUrms_pos] with φ hφ hreg hRecφ hOrd hUnSqφ hGφ hUφ
    have hφIoo : φ ∈ Set.Ioo S.Φ₀ S.Φ_L := ⟨lt_of_le_of_lt hΦion_lo hφ.1, hφ.2⟩
    have hφIcc : φ ∈ Set.Icc S.Φ₀ S.Φ_L := ⟨hφIoo.1.le, hφIoo.2.le⟩
    have hfg_int : Integrable (fun x => I.n_ion x * inner ℝ (I.u x) (outwardNormal S.Φ_eff x))
        ((S.σ φ).restrict (S.surf φ)) := by
      refine (I.hFlux_trace φ hφIcc).congr_fun (fun x _ => ?_) (S.measurableSet_surf φ hφIcc)
      simp only [inner_smul_left, RCLike.conj_to_real]
    have hgrad_meas : AEStronglyMeasurable (fun x => ‖grad3 S.Φ_eff x‖)
        ((S.σ φ).restrict (S.surf φ)) :=
      (S.continuousOn_grad_Φ.mono (S.surf_sub_closure φ hφIcc)).norm.aestronglyMeasurable
        (S.measurableSet_surf φ hφIcc)
    have hn_meas : AEStronglyMeasurable (fun x => (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖)
        ((S.σ φ).restrict (S.surf φ)) :=
      ((I.hn_ion_meas.pow_const 2).aemeasurable.div hgrad_meas.aemeasurable).aestronglyMeasurable
    have hn_le : ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)),
        ‖(I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖‖ ≤
          (I.α_B x * (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖) / α_min := by
      filter_upwards [ae_restrict_mem (S.measurableSet_surf φ hφIcc)] with x hx
      have hdom : x ∈ S.dom := S.surf_interior_sub φ hφIoo hx
      have h1 : (I.n_ion x) ^ 2 ≤ I.α_B x * (I.n_ion x) ^ 2 / α_min := by
        rw [le_div_iff₀ hα_pos]
        have := mul_le_mul_of_nonneg_right (hα_lb x hdom) (sq_nonneg (I.n_ion x))
        linarith
      have hnn : 0 ≤ (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖ := div_nonneg (sq_nonneg _) (norm_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      have hcomm : (I.α_B x * (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖) / α_min =
          (I.α_B x * (I.n_ion x) ^ 2 / α_min) / ‖grad3 S.Φ_eff x‖ := by
        ring
      rw [hcomm]
      exact div_le_div_of_nonneg_right h1 (norm_nonneg _)
    have hn_int : Integrable (fun x => (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖)
        ((S.σ φ).restrict (S.surf φ)) :=
      (hRecφ.div_const α_min).mono' hn_meas hn_le
    have hw_pos : ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)), 0 < ‖grad3 S.Φ_eff x‖ := by
      filter_upwards [hreg] with x hx; exact norm_pos_iff.mpr hx
    have hcs := weighted_cauchy_schwarz hw_pos hn_int hUnSqφ hfg_int
    change (I.NdotAt φ) ^ 2 ≤
      (∫ x in S.surf φ, (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)) *
      (∫ x in S.surf φ, (inner ℝ (I.u x) (outwardNormal S.Φ_eff x)) ^ 2 * ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)) at hcs
    have hsq_ord : (I.NdotAt S.Φ_L) ^ 2 ≤ (I.NdotAt φ) ^ 2 := by nlinarith [hNesc, hOrd]
    have hrec_int_le : (∫ x in S.surf φ, (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)) ≤
        (∫ x in S.surf φ, I.α_B x * (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)) / α_min := by
      have hle_pt : (fun x => (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖) ≤ᵐ[(S.σ φ).restrict (S.surf φ)]
          fun x => (I.α_B x * (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖) / α_min := by
        filter_upwards [hn_le] with x hx
        have hnn : 0 ≤ (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖ := div_nonneg (sq_nonneg _) (norm_nonneg _)
        rwa [Real.norm_of_nonneg hnn] at hx
      calc ∫ x in S.surf φ, (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)
          ≤ ∫ x in S.surf φ, (I.α_B x * (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖) / α_min ∂(S.σ φ) :=
            integral_mono_ae hn_int (hRecφ.div_const α_min) hle_pt
        _ = (∫ x in S.surf φ, I.α_B x * (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)) / α_min :=
            integral_div _ _
    have hUeq : ∫ x in S.surf φ,
        (inner ℝ (I.u x) (outwardNormal S.Φ_eff x)) ^ 2 * ‖grad3 S.Φ_eff x‖ ∂(S.σ φ) =
        S.G_grav φ * I.uRmsSq φ := by
      unfold IonFlow.uRmsSq; field_simp [hGφ.ne']
    rw [hUeq] at hcs
    have hprod_pos : 0 < S.G_grav φ * I.uRmsSq φ := mul_pos hGφ hUφ
    have h1 : (I.NdotAt S.Φ_L) ^ 2 ≤
        ((∫ x in S.surf φ, I.α_B x * (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)) / α_min) *
          (S.G_grav φ * I.uRmsSq φ) :=
      le_trans hsq_ord (le_trans hcs (mul_le_mul_of_nonneg_right hrec_int_le hprod_pos.le))
    rw [div_le_iff₀ hprod_pos]
    have h2 := mul_le_mul_of_nonneg_left h1 hα_pos.le
    have h3 : α_min * ((∫ x in S.surf φ, I.α_B x * (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)) / α_min *
        (S.G_grav φ * I.uRmsSq φ)) =
        (∫ x in S.surf φ, I.α_B x * (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)) *
        (S.G_grav φ * I.uRmsSq φ) := by field_simp [hα_pos.ne']
    linarith
  have hpi : 0 < 4 * Real.pi * S.G * S.M_p := by have := Real.pi_pos; have := S.hG; have := S.hMp; positivity
  have hdPhi_ion : 0 < S.Φ_L - Φ_ion := by linarith
  have hquad_ion := thm_2a_averaged_quadratic_law hΦion_hi S.hG S.hMp hα_pos hNesc
    (by
      have h1 : ∫ φ in Φ_ion..S.Φ_L,
          ∫ x in S.surf φ, I.α_B x * (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ) ≤
          ∫ x in S.dom, I.α_B x * (I.n_ion x) ^ 2 := by
        rw [← hco.2.2]; exact hrec_band_le
      linarith : I.NdotAt S.Φ_L * (S.Φ_L - Φ_ion) +
        ∫ φ in Φ_ion..S.Φ_L,
          ∫ x in S.surf φ, I.α_B x * (I.n_ion x) ^ 2 / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ) ≤
        I.NdotAt S.Φ_L * (S.Φ_L - Φ_ion) + (I.N_phot + I.NdotAt S.Φ₀ - I.NdotAt S.Φ_L))
    hco.2.1 hCS_ion (by filter_upwards [hG_pos_ae, hUrms_pos] with φ h1 h2; exact mul_pos h1 h2)
    hInvInt
  change I.NdotAt S.Φ_L * (S.Φ_L - Φ_ion) +
    (α_min * (S.Φ_L - Φ_ion) * I.invUeffPlusSq Φ_ion / (4 * Real.pi * S.G * S.M_p)) *
      (I.NdotAt S.Φ_L) ^ 2 ≤
    I.NdotAt S.Φ_L * (S.Φ_L - Φ_ion) + (I.N_phot + I.NdotAt S.Φ₀ - I.NdotAt S.Φ_L) at hquad_ion
  linarith

end AtmosphericEscape.Proofs

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AtmosphericEscape.Defs.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Theorem 5(a): 3D XUV Optical-Depth Closure

Proves directly from Mathlib v4.37.1:
- `thm_5a_part1_roche_shadow_jensen`: Roche-shadow Jensen law via 3D Fubini (`Point2 × ℝ ≃ᵐ Point3`)
  and concavity of `τ ↦ 1 - exp(-τ)` (given positive beam parameters, measurable positive finite
  shadow `D_Roche`, and nonnegative integrable `n_abs` supported over `D_Roche`).
- `thm_5a_part2_optical_depth_closure`: Single-cutoff self-consistent cooling–optical-depth closure
  using the shadow–disk intersection area `A_star = vol(D_Roche ∩ {‖b‖ ≤ R_star})` (without cutoff
  minimization), via `L²` Cauchy–Schwarz on the outer Roche halo `𝒟_out(R_*)`.
-/

@[expose] public section

namespace AtmosphericEscape.Proofs

open MeasureTheory Filter Topology

/-- Measure-preserving equivalence `beamMeasEquiv : Point2 × ℝ ≃ᵐ Point3` mapping
`(b, x) ↦ beamPoint b x = ![x, b 0, b 1]` with inverse `r ↦ (impactParam r, r 0)`. -/
private noncomputable def beamMeasEquiv : (Point2 × ℝ) ≃ᵐ Point3 :=
  ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.prodCongr (MeasurableEquiv.refl ℝ))
    |>.trans (MeasurableEquiv.prodComm)
    |>.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
    |>.trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

private lemma beamMeasEquiv_apply (p : Point2 × ℝ) :
    beamMeasEquiv p = beamPoint p.1 p.2 := by
  ext i
  fin_cases i <;> rfl

private lemma beamMeasEquiv_symm_apply (r : Point3) :
    beamMeasEquiv.symm r = (impactParam r, r 0) := by
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i <;> rfl
  · rfl

private lemma measurePreserving_beamMeasEquiv :
    MeasurePreserving beamMeasEquiv (volume.prod volume) volume := by
  unfold beamMeasEquiv
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have h2 : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.prodCongr (MeasurableEquiv.refl ℝ))
      (volume.prod volume) (volume.prod volume) :=
    h1.prod (MeasurePreserving.id volume)
  have h3 : MeasurePreserving (MeasurableEquiv.prodComm (α := Fin 2 → ℝ) (β := ℝ))
      (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have h4 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
      (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have h5 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  exact h5.comp (h4.comp (h3.comp h2))

private lemma integral_point3_fubini {f : Point3 → ℝ} (hf : Integrable f volume) :
    (∫ r : Point3, f r) = ∫ b : Point2, ∫ x : ℝ, f (beamPoint b x) := by
  have hcomp := measurePreserving_beamMeasEquiv.integral_comp' f
  have hprod : Integrable (fun p : Point2 × ℝ => f (beamMeasEquiv p)) (volume.prod volume) :=
    (measurePreserving_beamMeasEquiv.integrable_comp_emb beamMeasEquiv.measurableEmbedding).mpr hf
  rw [← hcomp, integral_prod _ hprod]
  simp only [beamMeasEquiv_apply]

private lemma setIntegral_impactParam_fubini {E : Set Point2} (hE : MeasurableSet E)
    {f : Point3 → ℝ} (hf : Integrable f volume) :
    (∫ r in {r : Point3 | impactParam r ∈ E}, f r) =
      ∫ b in E, ∫ x : ℝ, f (beamPoint b x) := by
  have hpre : {r : Point3 | impactParam r ∈ E} = beamMeasEquiv '' (E ×ˢ Set.univ) := by
    ext r
    constructor
    · intro hr
      refine ⟨(impactParam r, r 0), ⟨hr, trivial⟩, ?_⟩
      rw [← beamMeasEquiv_symm_apply r, MeasurableEquiv.apply_symm_apply]
    · rintro ⟨⟨b, x⟩, ⟨hb, _⟩, rfl⟩
      rw [beamMeasEquiv_apply]
      have : impactParam (beamPoint b x) = b := by
        ext i; fin_cases i <;> simp [impactParam, beamPoint]
      simpa [this] using hb
  have hind : Integrable (Set.indicator {r : Point3 | impactParam r ∈ E} f) volume :=
    hf.indicator (by
      rw [hpre]
      exact beamMeasEquiv.measurableEmbedding.measurableSet_image.mpr (hE.prod MeasurableSet.univ))
  rw [← integral_indicator (by
      rw [hpre]
      exact beamMeasEquiv.measurableEmbedding.measurableSet_image.mpr (hE.prod MeasurableSet.univ)),
    integral_point3_fubini hind]
  rw [← integral_indicator hE]
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  by_cases hb : b ∈ E
  · simp only [Set.indicator_of_mem hb]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hmem : beamPoint b x ∈ {r : Point3 | impactParam r ∈ E} := by
      have : impactParam (beamPoint b x) = b := by
        ext i; fin_cases i <;> simp [impactParam, beamPoint]
      simpa [this] using hb
    simp [Set.indicator_of_mem hmem]
  · simp only [Set.indicator_of_notMem hb]
    have hzero : ∀ x : ℝ, Set.indicator {r : Point3 | impactParam r ∈ E} f (beamPoint b x) = 0 := by
      intro x
      have hnot : beamPoint b x ∉ {r : Point3 | impactParam r ∈ E} := by
        have : impactParam (beamPoint b x) = b := by
          ext i; fin_cases i <;> simp [impactParam, beamPoint]
        simpa [this] using hb
      simp [Set.indicator_of_notMem hnot]
    simp [hzero]

/-- **Theorem 5(a)(1) (Roche-shadow Jensen law):**
For parallel XUV irradiance `F_XUV > 0` illuminating absorbing gas `n_abs ≥ 0` supported over a
measurable projected shadow `D_Roche ⊂ ℝ²` of positive finite area `A_Roche = area(D_Roche)`,
proves `P_XUV^abs ≤ F_XUV A_Roche (1 - exp(-σ_abs M_abs / (m_abs A_Roche))) ≤ F_XUV min(A_Roche, σ_abs M_abs / m_abs)`. -/
theorem thm_5a_part1_roche_shadow_jensen
    {F_XUV σ_abs m_abs : ℝ}
    (hF : 0 < F_XUV) (hσ : 0 < σ_abs) (hm : 0 < m_abs)
    {D_Roche : Set Point2}
    (hD_meas : MeasurableSet D_Roche)
    (hD_pos : 0 < (volume D_Roche).toReal)
    (hD_fin : volume D_Roche ≠ ⊤)
    {n_abs : Point3 → ℝ}
    (hn_nonneg : ∀ r, 0 ≤ n_abs r)
    (hn_supp : ∀ r, impactParam r ∉ D_Roche → n_abs r = 0)
    (hn_int : Integrable n_abs volume) :
    let A_Roche := (volume D_Roche).toReal
    let τ : Point2 → ℝ := fun b => ∫ x : ℝ, σ_abs * n_abs (beamPoint b x)
    let P_XUV_abs := F_XUV * ∫ b in D_Roche, (1 - Real.exp (-τ b))
    let M_abs := ∫ r : Point3, m_abs * n_abs r
    P_XUV_abs ≤ F_XUV * A_Roche * (1 - Real.exp (-(σ_abs * M_abs / (m_abs * A_Roche)))) ∧
    F_XUV * A_Roche * (1 - Real.exp (-(σ_abs * M_abs / (m_abs * A_Roche)))) ≤
      F_XUV * min A_Roche (σ_abs * M_abs / m_abs) := by
  intro A_Roche τ P_XUV_abs M_abs
  have hD_ne_zero : volume D_Roche ≠ 0 := by
    intro h0; rw [h0, ENNReal.toReal_zero] at hD_pos; linarith
  -- 1. Identify `∫_{D_Roche} τ = (σ_abs / m_abs) * M_abs` and integrability of `τ`.
  have hτ_nonneg : ∀ b, 0 ≤ τ b := fun b =>
    integral_nonneg fun x => mul_nonneg hσ.le (hn_nonneg _)
  have hσn_int : Integrable (fun r : Point3 => σ_abs * n_abs r) volume := hn_int.const_mul σ_abs
  have hτ_int_all : Integrable τ volume := by
    have hprod : Integrable (fun p : Point2 × ℝ => σ_abs * n_abs (beamMeasEquiv p)) (volume.prod volume) :=
      (measurePreserving_beamMeasEquiv.integrable_comp_emb beamMeasEquiv.measurableEmbedding).mpr hσn_int
    have h := hprod.integral_prod_left
    simpa [τ, beamMeasEquiv_apply] using h
  have hτ_int_D : IntegrableOn τ D_Roche volume := hτ_int_all.integrableOn
  have hτ_sum : ∫ b in D_Roche, τ b = σ_abs * M_abs / m_abs := by
    have hfub := setIntegral_impactParam_fubini hD_meas hσn_int
    have hsupp_eq : ∫ r in {r : Point3 | impactParam r ∈ D_Roche}, σ_abs * n_abs r =
        ∫ r : Point3, σ_abs * n_abs r := by
      rw [← integral_indicator (by
        have hpre : {r : Point3 | impactParam r ∈ D_Roche} =
            beamMeasEquiv '' (D_Roche ×ˢ Set.univ) := by
          ext r; constructor
          · intro hr; refine ⟨(impactParam r, r 0), ⟨hr, trivial⟩, ?_⟩
            rw [← beamMeasEquiv_symm_apply r, MeasurableEquiv.apply_symm_apply]
          · rintro ⟨⟨b, x⟩, ⟨hb, _⟩, rfl⟩; rw [beamMeasEquiv_apply]
            have : impactParam (beamPoint b x) = b := by ext i; fin_cases i <;> simp [impactParam, beamPoint]
            simpa [this] using hb
        rw [hpre]
        exact beamMeasEquiv.measurableEmbedding.measurableSet_image.mpr (hD_meas.prod MeasurableSet.univ))]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      by_cases hr : impactParam r ∈ D_Roche
      · rw [Set.indicator_of_mem (show r ∈ {r : Point3 | impactParam r ∈ D_Roche} from hr)]
      · rw [Set.indicator_of_notMem (show r ∉ {r : Point3 | impactParam r ∈ D_Roche} from hr)]
        dsimp only
        rw [hn_supp r hr, mul_zero]
    rw [← hfub, hsupp_eq, integral_const_mul]
    simp only [M_abs, integral_const_mul]
    field_simp [hm.ne']
  -- 2. Apply Jensen's inequality (`ConcaveOn.le_map_integral`) on uniform probability measure `μ_D`.
  let μ_D : Measure Point2 := (volume D_Roche)⁻¹ • volume.restrict D_Roche
  have : IsProbabilityMeasure μ_D := by
    refine ⟨?_⟩
    simp only [μ_D, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hD_ne_zero hD_fin
  have hg_concave : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t => 1 - Real.exp (-t)) := by
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t => Real.exp (-t)) := by
      have h1 : ConvexOn ℝ Set.univ (fun t : ℝ => Real.exp (-t)) :=
        convexOn_exp.comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      exact h1.subset (Set.subset_univ _) (convex_Ici 0)
    have h2 : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t => -Real.exp (-t)) := hconv.neg
    have h3 : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun _ : ℝ => (1 : ℝ)) := concaveOn_const 1 (convex_Ici 0)
    have hsum := h3.add h2
    refine ⟨hsum.1, fun x hx y hy a b ha hb hab => ?_⟩
    simpa [sub_eq_add_neg] using hsum.2 hx hy ha hb hab
  have hg_cont : ContinuousOn (fun t : ℝ => 1 - Real.exp (-t)) (Set.Ici 0) :=
    (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
  have hτ_int_μ : Integrable τ μ_D :=
    hτ_int_D.smul_measure (ENNReal.inv_ne_top.mpr hD_ne_zero)
  have hgτ_int_μ : Integrable (fun b => 1 - Real.exp (-τ b)) μ_D := by
    have hmeas : AEStronglyMeasurable (fun b => 1 - Real.exp (-τ b)) μ_D :=
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).comp_aestronglyMeasurable
        hτ_int_μ.aestronglyMeasurable
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas (ae_of_all _ fun b => ?_)
    have hnn : 0 ≤ 1 - Real.exp (-τ b) := by
      have : Real.exp (-τ b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hτ_nonneg b])
      linarith
    have hle1 : 1 - Real.exp (-τ b) ≤ 1 := by linarith [Real.exp_pos (-τ b)]
    rw [Real.norm_of_nonneg hnn]
    exact hle1
  have hjensen := hg_concave.le_map_integral hg_cont isClosed_Ici
    (ae_of_all _ fun b => hτ_nonneg b) hτ_int_μ hgτ_int_μ
  have hμ_int : ∀ f : Point2 → ℝ, ∫ b, f b ∂μ_D = A_Roche⁻¹ * ∫ b in D_Roche, f b := by
    intro f
    simp only [μ_D, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, A_Roche]
  rw [hμ_int, hμ_int, hτ_sum] at hjensen
  have hmean_eq : A_Roche⁻¹ * (σ_abs * M_abs / m_abs) = σ_abs * M_abs / (m_abs * A_Roche) := by
    field_simp [hm.ne', hD_pos.ne']
  rw [hmean_eq] at hjensen
  have hpart1 : P_XUV_abs ≤ F_XUV * A_Roche * (1 - Real.exp (-(σ_abs * M_abs / (m_abs * A_Roche)))) := by
    have hmul := mul_le_mul_of_nonneg_left hjensen (mul_pos hF hD_pos).le
    have hlhs : F_XUV * A_Roche * (A_Roche⁻¹ * ∫ b in D_Roche, (1 - Real.exp (-τ b))) = P_XUV_abs := by
      simp only [P_XUV_abs]
      have hAne : A_Roche ≠ 0 := hD_pos.ne'
      rw [mul_assoc, ← mul_assoc A_Roche, mul_inv_cancel₀ hAne, one_mul]
    linarith
  refine ⟨hpart1, ?_⟩
  set u := σ_abs * M_abs / (m_abs * A_Roche)
  have hM_nn : 0 ≤ M_abs := integral_nonneg fun r => mul_nonneg hm.le (hn_nonneg r)
  have hu_nn : 0 ≤ u := by positivity
  have h1 : 1 - Real.exp (-u) ≤ 1 := by linarith [Real.exp_pos (-u)]
  have h2 : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
  rw [mul_min_of_nonneg _ _ hF.le, le_min_iff]
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos hF hD_pos).le
    linarith
  · have := mul_le_mul_of_nonneg_left h2 (mul_pos hF hD_pos).le
    have hAne : A_Roche ≠ 0 := hD_pos.ne'
    have heq : F_XUV * A_Roche * u = F_XUV * (σ_abs * M_abs / m_abs) := by
      simp only [u]; field_simp [hm.ne', hAne]
    linarith

/-- **Theorem 5(a)(2) (Single-cutoff optical-depth closure with shadow–disk intersection area `A_*`):**
For any disk cutoff `R_* ≥ 0` with inner shadow `D_in = {b ∈ D_Roche | ‖b‖ ≤ R_*}` of area `A_*`
and outer halo `𝒟_out = {r ∈ 𝒟_Roche | R_* < ‖impactParam r‖}` of finite volume `V_out`,
if `0 ≤ n_abs ≤ ρ / m_abs` and `∫_{𝒟_out} Λ₀ ρ² ≤ P_XUV^abs + E₀⁺`, then
`P_XUV^abs ≤ closureUpperBound F_XUV ((σ_abs / m_abs) √(V_out / Λ₀)) A_* E₀⁺`. -/
theorem thm_5a_part2_optical_depth_closure
    {F_XUV σ_abs m_abs Λ₀ R_star E0plus : ℝ}
    (hF : 0 < F_XUV) (hσ : 0 < σ_abs) (hm : 0 < m_abs)
    (hΛ₀ : 0 < Λ₀) (_hR : 0 ≤ R_star) (hE0 : 0 ≤ E0plus)
    {Dom_Roche : Set Point3} {D_Roche : Set Point2}
    (hDom_meas : MeasurableSet Dom_Roche)
    (hDom_fin : volume Dom_Roche ≠ ⊤)
    (hD_meas : MeasurableSet D_Roche)
    (hD_fin : volume D_Roche ≠ ⊤)
    (hProj : ∀ r ∈ Dom_Roche, impactParam r ∈ D_Roche)
    {n_abs ρ : Point3 → ℝ}
    (hn_nonneg : ∀ r, 0 ≤ n_abs r)
    (hn_supp : ∀ r, r ∉ Dom_Roche → n_abs r = 0)
    (hn_le_ρ : ∀ r, m_abs * n_abs r ≤ ρ r)
    (hρ_nonneg : ∀ r, 0 ≤ ρ r)
    (hn_int : Integrable n_abs volume)
    (hρ_sq_int : IntegrableOn (fun r => (ρ r) ^ 2)
      (Dom_Roche ∩ {r : Point3 | R_star < ‖impactParam r‖}) volume)
    (hBudget :
      let τ : Point2 → ℝ := fun b => ∫ x : ℝ, σ_abs * n_abs (beamPoint b x)
      let P_XUV_abs := F_XUV * ∫ b in D_Roche, (1 - Real.exp (-τ b))
      ∫ r in (Dom_Roche ∩ {r : Point3 | R_star < ‖impactParam r‖}), Λ₀ * (ρ r) ^ 2 ≤
        P_XUV_abs + E0plus) :
    let τ : Point2 → ℝ := fun b => ∫ x : ℝ, σ_abs * n_abs (beamPoint b x)
    let P_XUV_abs := F_XUV * ∫ b in D_Roche, (1 - Real.exp (-τ b))
    let A_star := (volume (D_Roche ∩ {b : Point2 | ‖b‖ ≤ R_star})).toReal
    let V_out := (volume (Dom_Roche ∩ {r : Point3 | R_star < ‖impactParam r‖})).toReal
    let β_opt := (σ_abs / m_abs) * Real.sqrt (V_out / Λ₀)
    P_XUV_abs ≤ closureUpperBound F_XUV β_opt A_star E0plus := by
  intro τ P_XUV_abs A_star V_out β_opt
  let D_in : Set Point2 := D_Roche ∩ {b : Point2 | ‖b‖ ≤ R_star}
  let D_out : Set Point2 := D_Roche ∩ {b : Point2 | R_star < ‖b‖}
  let Dom_out : Set Point3 := Dom_Roche ∩ {r : Point3 | R_star < ‖impactParam r‖}
  have hDin_meas : MeasurableSet D_in :=
    hD_meas.inter (measurableSet_le continuous_norm.measurable measurable_const)
  have hDout_meas : MeasurableSet D_out :=
    hD_meas.inter (measurableSet_lt measurable_const continuous_norm.measurable)
  have hImpact_cont : Continuous impactParam := by
    unfold impactParam
    have h0 : Continuous (fun r : Point3 => r 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
    have h1 : Continuous (fun r : Point3 => r 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    have hvec : Continuous (fun r : Point3 => (![r 1, r 2] : Fin 2 → ℝ)) := by
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · simpa using h0
      · simpa using h1
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hvec
  have hDom_out_meas : MeasurableSet Dom_out :=
    hDom_meas.inter (measurableSet_lt measurable_const (continuous_norm.comp hImpact_cont).measurable)
  have hτ_nn : ∀ b, 0 ≤ τ b := fun b => integral_nonneg fun x => mul_nonneg hσ.le (hn_nonneg _)
  have hσn_int : Integrable (fun r : Point3 => σ_abs * n_abs r) volume := hn_int.const_mul σ_abs
  have hτ_int_all : Integrable τ volume := by
    have hprod : Integrable (fun p : Point2 × ℝ => σ_abs * n_abs (beamMeasEquiv p)) (volume.prod volume) :=
      (measurePreserving_beamMeasEquiv.integrable_comp_emb beamMeasEquiv.measurableEmbedding).mpr hσn_int
    simpa [τ, beamMeasEquiv_apply] using hprod.integral_prod_left
  have hg_int_D : ∀ E : Set Point2, E ⊆ D_Roche →
      IntegrableOn (fun b => 1 - Real.exp (-τ b)) E volume := by
    intro E hE
    have hE_fin : volume E ≠ ⊤ := ne_top_of_le_ne_top hD_fin (measure_mono hE)
    have hmeas : AEStronglyMeasurable (fun b => 1 - Real.exp (-τ b)) (volume.restrict E) :=
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).comp_aestronglyMeasurable
        hτ_int_all.integrableOn.aestronglyMeasurable
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := hE_fin)) hmeas
      (ae_of_all _ fun b => ?_)
    have hnn : 0 ≤ 1 - Real.exp (-τ b) := by linarith [Real.exp_le_one_iff.mpr (by linarith [hτ_nn b] : -τ b ≤ 0)]
    rw [Real.norm_of_nonneg hnn]
    linarith [Real.exp_pos (-τ b)]
  -- 1. Split `D_Roche = D_in ⊔ D_out`
  have hD_union : D_Roche = D_in ∪ D_out := by
    ext b; simp only [D_in, D_out, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hb; rcases le_or_gt ‖b‖ R_star with h | h; exact Or.inl ⟨hb, h⟩; exact Or.inr ⟨hb, h⟩
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
  have hD_disj : Disjoint D_in D_out := by
    rw [Set.disjoint_left]
    intro b h1 h2
    simp only [D_in, D_out, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
    linarith
  have hsplit : ∫ b in D_Roche, (1 - Real.exp (-τ b)) =
      (∫ b in D_in, (1 - Real.exp (-τ b))) + (∫ b in D_out, (1 - Real.exp (-τ b))) := by
    rw [hD_union, setIntegral_union hD_disj hDout_meas
      (hg_int_D D_in Set.inter_subset_left) (hg_int_D D_out Set.inter_subset_left)]
  have hIn_le : ∫ b in D_in, (1 - Real.exp (-τ b)) ≤ A_star := by
    have hDin_fin : volume D_in ≠ ⊤ := ne_top_of_le_ne_top hD_fin (measure_mono Set.inter_subset_left)
    calc ∫ b in D_in, (1 - Real.exp (-τ b))
        ≤ ∫ _ in D_in, (1 : ℝ) :=
          setIntegral_mono_on (hg_int_D D_in Set.inter_subset_left)
            (integrableOn_const (hs := hDin_fin)) hDin_meas (fun b _ => by linarith [Real.exp_pos (-τ b)])
      _ = A_star := by rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have hOut_le1 : ∫ b in D_out, (1 - Real.exp (-τ b)) ≤ ∫ b in D_out, τ b :=
    setIntegral_mono_on (hg_int_D D_out Set.inter_subset_left) hτ_int_all.integrableOn hDout_meas
      (fun b _ => by linarith [Real.add_one_le_exp (-τ b)])
  -- 2. Fubini on `D_out` and `m_abs * n_abs ≤ ρ`
  have hOut_eq_Dom : ∫ b in D_out, τ b = ∫ r in Dom_out, σ_abs * n_abs r := by
    rw [← setIntegral_impactParam_fubini hDout_meas hσn_int]
    have hpre_meas : MeasurableSet {r : Point3 | impactParam r ∈ D_out} :=
      hDout_meas.preimage hImpact_cont.measurable
    rw [← integral_indicator hpre_meas, ← integral_indicator hDom_out_meas]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    by_cases hr : r ∈ Dom_Roche
    · by_cases hgt : R_star < ‖impactParam r‖
      · have h1 : r ∈ {r : Point3 | impactParam r ∈ D_out} := ⟨hProj r hr, hgt⟩
        have h2 : r ∈ Dom_out := ⟨hr, hgt⟩
        simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : r ∉ {r : Point3 | impactParam r ∈ D_out} := fun h => hgt h.2
        have h2 : r ∉ Dom_out := fun h => hgt h.2
        simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have h2 : r ∉ Dom_out := fun h => hr h.1
      rw [Set.indicator_of_notMem h2]
      by_cases h1 : r ∈ {r : Point3 | impactParam r ∈ D_out}
      · simp [Set.indicator_of_mem h1, hn_supp r hr]
      · simp [Set.indicator_of_notMem h1]
  -- 3. Cauchy–Schwarz on `Dom_out`: `(∫_{Dom_out} ρ)² ≤ V_out * ∫_{Dom_out} ρ²`
  have hDom_out_fin : volume Dom_out ≠ ⊤ :=
    ne_top_of_le_ne_top hDom_fin (measure_mono Set.inter_subset_left)
  have hρ_int_out : IntegrableOn ρ Dom_out volume := by
    have hmeas : AEStronglyMeasurable ρ (volume.restrict Dom_out) := by
      have hsq_meas : AEStronglyMeasurable (fun r => (ρ r) ^ 2) (volume.restrict Dom_out) :=
        hρ_sq_int.aestronglyMeasurable
      have heq : (fun r => Real.sqrt ((ρ r) ^ 2)) = ρ := by
        ext r; exact Real.sqrt_sq (hρ_nonneg r)
      rw [← heq]
      exact Real.continuous_sqrt.comp_aestronglyMeasurable hsq_meas
    refine Integrable.mono' ((integrableOn_const (C := (1 : ℝ)) (hs := hDom_out_fin)).add hρ_sq_int)
      hmeas (ae_of_all _ fun r => ?_)
    rw [Real.norm_of_nonneg (hρ_nonneg r)]
    change ρ r ≤ 1 + (ρ r) ^ 2
    nlinarith [sq_nonneg (ρ r - 1)]
  have hCS_out : (∫ r in Dom_out, ρ r) ^ 2 ≤ V_out * ∫ r in Dom_out, (ρ r) ^ 2 := by
    set B := ∫ r in Dom_out, ρ r
    set A := ∫ r in Dom_out, (ρ r) ^ 2
    have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * V_out := by
      intro t
      have h1 : IntegrableOn (fun r => (ρ r) ^ 2 - 2 * t * ρ r) Dom_out volume :=
        hρ_sq_int.sub (hρ_int_out.const_mul (2 * t))
      have h2 : IntegrableOn (fun _ => t ^ 2) Dom_out volume := integrableOn_const (hs := hDom_out_fin)
      have hnn : 0 ≤ ∫ r in Dom_out, ((ρ r) ^ 2 - 2 * t * ρ r + t ^ 2) :=
        setIntegral_nonneg hDom_out_meas fun r _ => by nlinarith [sq_nonneg (ρ r - t)]
      rw [integral_add h1 h2, integral_sub hρ_sq_int (hρ_int_out.const_mul (2 * t)),
        integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def] at hnn
      linarith
    have hV_nn : 0 ≤ V_out := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hV_nn with hV0 | hV_pos
    · have hB0 : B = 0 := by
        by_contra hne
        have := hquad ((A + 1) / (2 * B))
        rw [← hV0, mul_zero, add_zero] at this
        have heq : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hne]
        linarith
      rw [hB0, zero_pow (by norm_num), ← hV0, zero_mul]
    · have hmin := hquad (B / V_out)
      have heq : A - 2 * (B / V_out) * B + (B / V_out) ^ 2 * V_out = (A * V_out - B ^ 2) / V_out := by
        field_simp [hV_pos.ne']; ring
      rw [heq, div_nonneg_iff] at hmin
      rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hP_nn : 0 ≤ P_XUV_abs := by
    refine mul_nonneg hF.le (setIntegral_nonneg hD_meas fun b _ => ?_)
    linarith [Real.exp_le_one_iff.mpr (by linarith [hτ_nn b] : -τ b ≤ 0)]
  have hBud : ∫ r in Dom_out, (ρ r) ^ 2 ≤ (P_XUV_abs + E0plus) / Λ₀ := by
    rw [le_div_iff₀ hΛ₀]
    have h1 := hBudget
    rw [integral_const_mul] at h1
    linarith
  have hρ_le_sqrt : ∫ r in Dom_out, ρ r ≤ Real.sqrt (V_out / Λ₀) * Real.sqrt (P_XUV_abs + E0plus) := by
    have hsq : (∫ r in Dom_out, ρ r) ^ 2 ≤ (V_out / Λ₀) * (P_XUV_abs + E0plus) := by
      have hV_nn : 0 ≤ V_out := ENNReal.toReal_nonneg
      have h1 := mul_le_mul_of_nonneg_left hBud hV_nn
      have heq : V_out * ((P_XUV_abs + E0plus) / Λ₀) = (V_out / Λ₀) * (P_XUV_abs + E0plus) := by ring
      linarith [hCS_out]
    calc ∫ r in Dom_out, ρ r ≤ Real.sqrt ((∫ r in Dom_out, ρ r) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
      _ ≤ Real.sqrt ((V_out / Λ₀) * (P_XUV_abs + E0plus)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (V_out / Λ₀) * Real.sqrt (P_XUV_abs + E0plus) :=
          Real.sqrt_mul (div_nonneg ENNReal.toReal_nonneg hΛ₀.le) _
  have hOut_le2 : ∫ r in Dom_out, σ_abs * n_abs r ≤ β_opt * Real.sqrt (P_XUV_abs + E0plus) := by
    have hpt : ∀ r ∈ Dom_out, σ_abs * n_abs r ≤ (σ_abs / m_abs) * ρ r := fun r _ => by
      have := mul_le_mul_of_nonneg_left (hn_le_ρ r) (div_nonneg hσ.le hm.le)
      have heq : σ_abs / m_abs * (m_abs * n_abs r) = σ_abs * n_abs r := by field_simp [hm.ne']
      linarith
    have h1 : ∫ r in Dom_out, σ_abs * n_abs r ≤ (σ_abs / m_abs) * ∫ r in Dom_out, ρ r := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hσn_int.integrableOn (hρ_int_out.const_mul (σ_abs / m_abs))
        hDom_out_meas hpt
    have h2 := mul_le_mul_of_nonneg_left hρ_le_sqrt (div_nonneg hσ.le hm.le)
    simp only [β_opt]
    linarith
  have hP_le : P_XUV_abs ≤ F_XUV * A_star + F_XUV * β_opt * Real.sqrt (P_XUV_abs + E0plus) := by
    have htot : ∫ b in D_Roche, (1 - Real.exp (-τ b)) ≤
        A_star + β_opt * Real.sqrt (P_XUV_abs + E0plus) := by
      linarith [hsplit, hIn_le, hOut_le1, hOut_eq_Dom, hOut_le2]
    have := mul_le_mul_of_nonneg_left htot hF.le
    simp only [P_XUV_abs]
    linarith
  -- 4. Solve the scalar quadratic for `X = √(P_XUV_abs + E0plus)`.
  set X := Real.sqrt (P_XUV_abs + E0plus)
  have hX_nn : 0 ≤ X := Real.sqrt_nonneg _
  have hX_sq : X ^ 2 = P_XUV_abs + E0plus := Real.sq_sqrt (by linarith)
  have hquad_X : (X - F_XUV * β_opt / 2) ^ 2 ≤
      (F_XUV * β_opt / 2) ^ 2 + F_XUV * A_star + E0plus := by
    nlinarith [hP_le, hX_sq]
  have hX_le : X ≤ F_XUV * β_opt / 2 +
      Real.sqrt ((F_XUV * β_opt / 2) ^ 2 + F_XUV * A_star + E0plus) := by
    have h1 := Real.sqrt_le_sqrt hquad_X
    have h2 : X - F_XUV * β_opt / 2 ≤ Real.sqrt ((X - F_XUV * β_opt / 2) ^ 2) :=
      Real.le_sqrt_of_sq_le le_rfl
    linarith
  have hrhs_nn : 0 ≤ F_XUV * β_opt / 2 +
      Real.sqrt ((F_XUV * β_opt / 2) ^ 2 + F_XUV * A_star + E0plus) := by
    have hβ_nn : 0 ≤ β_opt := by positivity
    positivity
  have hsq_final : X ^ 2 ≤
      (F_XUV * β_opt / 2 + Real.sqrt ((F_XUV * β_opt / 2) ^ 2 + F_XUV * A_star + E0plus)) ^ 2 := by
    nlinarith
  unfold closureUpperBound
  linarith

end AtmosphericEscape.Proofs

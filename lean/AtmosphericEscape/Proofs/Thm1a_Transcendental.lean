-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AtmosphericEscape.Defs.Basic
public import AtmosphericEscape.Examples.Witnesses
public import AtmosphericEscape.Proofs.Core
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Field
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Theorem 1(1) & 1(3): 3D Roche–Gauss–Hölder Energy–Cooling Transcendental Law
-/

@[expose] public section

namespace AtmosphericEscape.Proofs

open MeasureTheory Filter Topology AtmosphericEscape.Examples

/-! ### 1. Analytic properties of `g(z) = z ln(1 + 1/z)` and transcendental root uniqueness -/

private noncomputable def transcG (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else z * Real.log (1 + 1 / z)

private lemma transcG_of_nonpos {z : ℝ} (hz : z ≤ 0) : transcG z = 0 := by
  unfold transcG
  exact ite_eq_left hz

private lemma transcG_of_pos {z : ℝ} (hz : 0 < z) :
    transcG z = z * Real.log (1 + 1 / z) := by
  unfold transcG
  exact ite_eq_right (not_le.mpr hz)

private lemma transcRHS_eq_transcG {Γ : ℝ} (hΓ : 0 < Γ) (y : ℝ) :
    transcRHS Γ y = transcG (Γ * y ^ 2) := by
  unfold transcRHS transcG
  have hnn : 0 ≤ Γ * y ^ 2 := by positivity
  by_cases h0 : Γ * y ^ 2 = 0
  · rw [ite_eq_left h0, ite_eq_left (le_of_eq h0)]
  · have hpos : 0 < Γ * y ^ 2 := lt_of_le_of_ne hnn (Ne.symm h0)
    rw [ite_eq_right h0, ite_eq_right (not_le.mpr hpos)]

private lemma transcG_pos {z : ℝ} (hz : 0 < z) : 0 < transcG z := by
  rw [transcG_of_pos hz]
  have h1 : 1 < 1 + 1 / z := by
    have : 0 < 1 / z := by positivity
    linarith
  exact mul_pos hz (Real.log_pos h1)

private lemma transcG_nonneg (z : ℝ) : 0 ≤ transcG z := by
  by_cases hz : z ≤ 0
  · rw [transcG_of_nonpos hz]
  · exact (transcG_pos (not_le.mp hz)).le

private lemma transcG_le_two_sqrt {z : ℝ} (hz : 0 ≤ z) :
    transcG z ≤ 2 * Real.sqrt z := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · rw [transcG_of_nonpos le_rfl, Real.sqrt_zero, mul_zero]
  · rw [transcG_of_pos hz_pos]
    have hsz_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
    have hsz_sq : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz
    have h_arg_pos : 0 < 1 + 1 / z := by positivity
    have h_sqrt_arg_pos : 0 < Real.sqrt (1 + 1 / z) := Real.sqrt_pos.mpr h_arg_pos
    have h_log_half : Real.log (1 + 1 / z) / 2 ≤ Real.sqrt (1 + 1 / z) - 1 := by
      rw [← Real.log_sqrt h_arg_pos.le]
      exact Real.log_le_sub_one_of_pos h_sqrt_arg_pos
    have h_sqrt_bound : Real.sqrt (1 + 1 / z) ≤ 1 + 1 / Real.sqrt z := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hne : Real.sqrt z ≠ 0 := hsz_pos.ne'
      have h_expand : (1 + 1 / Real.sqrt z) ^ 2 - (1 + 1 / (Real.sqrt z ^ 2)) =
          2 / Real.sqrt z := by
        field
      rw [hsz_sq] at h_expand
      have h_two_div_nn : 0 ≤ 2 / Real.sqrt z := by positivity
      linarith
    have h_log_le : Real.log (1 + 1 / z) ≤ 2 / Real.sqrt z := by
      calc Real.log (1 + 1 / z)
          ≤ (Real.sqrt (1 + 1 / z) - 1) * 2 :=
            (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h_log_half
        _ ≤ (1 + 1 / Real.sqrt z - 1) * 2 :=
            mul_le_mul_of_nonneg_right (sub_le_sub_right h_sqrt_bound 1) (by norm_num)
        _ = 2 / Real.sqrt z := by ring
    calc z * Real.log (1 + 1 / z)
        ≤ z * (2 / Real.sqrt z) := mul_le_mul_of_nonneg_left h_log_le hz_pos.le
      _ = (Real.sqrt z ^ 2) * (2 / Real.sqrt z) := by rw [hsz_sq]
      _ = 2 * Real.sqrt z := by
          have hne : Real.sqrt z ≠ 0 := hsz_pos.ne'
          field

private lemma continuous_transcG : Continuous transcG := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · have h_eq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 z] transcG := by
      filter_upwards [Iio_mem_nhds hz_neg] with w hw
      exact (transcG_of_nonpos (le_of_lt hw)).symm
    exact continuousAt_const.congr h_eq
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨(ε / 4) ^ 2, by positivity, ?_⟩
    intro w hw
    rw [Real.dist_eq, sub_zero] at hw
    rw [Real.dist_eq, transcG_of_nonpos le_rfl, sub_zero]
    by_cases hw0 : w ≤ 0
    · rw [transcG_of_nonpos hw0, abs_zero]
      exact hε
    · have hw_pos : 0 < w := not_le.mp hw0
      rw [abs_of_pos hw_pos] at hw
      rw [abs_of_nonneg (transcG_nonneg w)]
      have h_sq : Real.sqrt w ≤ ε / 4 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, hw.le⟩
      have h_le : transcG w ≤ 2 * Real.sqrt w := transcG_le_two_sqrt hw_pos.le
      linarith
  · have h_eq : (fun w : ℝ => w * Real.log (1 + 1 / w)) =ᶠ[𝓝 z] transcG := by
      filter_upwards [Ioi_mem_nhds hz_pos] with w hw
      exact (transcG_of_pos hw).symm
    have h_cont : ContinuousAt (fun w : ℝ => w * Real.log (1 + 1 / w)) z := by
      have h1 : ContinuousAt (fun w : ℝ => 1 + 1 / w) z :=
        continuousAt_const.add (continuousAt_const.div₀ continuousAt_id hz_pos.ne')
      have h2 : 1 + 1 / z ≠ 0 := by positivity
      exact continuousAt_id.mul (h1.log h2)
    exact h_cont.congr h_eq

private lemma strictMonoOn_transcG : StrictMonoOn transcG (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_transcG.continuousOn ?_
  intro z hz
  rw [interior_Ici] at hz
  have hz_pos : 0 < z := hz
  have h_eq : transcG =ᶠ[𝓝 z] fun w : ℝ => w * (Real.log (w + 1) - Real.log w) := by
    filter_upwards [Ioi_mem_nhds hz_pos] with w hw
    have hw_pos : 0 < w := hw
    rw [transcG_of_pos hw_pos]
    have h_div : 1 + 1 / w = (w + 1) / w := by
      have hw0 : w ≠ 0 := hw_pos.ne'
      field
    rw [h_div, Real.log_div (by positivity) hw_pos.ne']
  have h_d1 : HasDerivAt (fun w : ℝ => Real.log (w + 1)) (1 / (z + 1)) z :=
    ((hasDerivAt_id' z).add_const 1).log (by positivity)
  have h_d2 : HasDerivAt (fun w : ℝ => Real.log w) (1 / z) z :=
    (hasDerivAt_id' z).log hz_pos.ne'
  have h_dsub : HasDerivAt (fun w : ℝ => Real.log (w + 1) - Real.log w)
      (1 / (z + 1) - 1 / z) z := h_d1.sub h_d2
  have h_dmul : HasDerivAt (fun w : ℝ => w * (Real.log (w + 1) - Real.log w))
      (1 * (Real.log (z + 1) - Real.log z) + z * (1 / (z + 1) - 1 / z)) z :=
    (hasDerivAt_id' z).mul h_dsub
  have h_dG : HasDerivAt transcG
      (1 * (Real.log (z + 1) - Real.log z) + z * (1 / (z + 1) - 1 / z)) z :=
    h_dmul.congr_of_eventuallyEq h_eq
  rw [h_dG.deriv]
  have h_div_z : 1 + 1 / z = (z + 1) / z := by
    have hz0 : z ≠ 0 := hz_pos.ne'
    field
  have h_log_eq : Real.log (z + 1) - Real.log z = Real.log (1 + 1 / z) := by
    rw [h_div_z, Real.log_div (by positivity) hz_pos.ne']
  have h_log_gt : 2 * (1 / z) / (1 / z + 2) < Real.log (1 + 1 / z) :=
    Real.lt_log_one_add_of_pos (by positivity)
  have h_alg : z * (1 / (z + 1) - 1 / z) = -1 / (z + 1) := by
    have hz0 : z ≠ 0 := hz_pos.ne'
    have hz1 : z + 1 ≠ 0 := by positivity
    field
  have h_f1 : 2 * (1 / z) / (1 / z + 2) = 2 / (1 + 2 * z) := by
    have hz0 : z ≠ 0 := hz_pos.ne'
    have hz2 : 1 / z + 2 ≠ 0 := by positivity
    have hz3 : 1 + 2 * z ≠ 0 := by positivity
    rw [div_eq_iff hz2]
    field
  have h_f2 : 2 / (1 + 2 * z) - 1 / (z + 1) = 1 / ((1 + 2 * z) * (z + 1)) := by
    have hz1 : z + 1 ≠ 0 := by positivity
    have hz3 : 1 + 2 * z ≠ 0 := by positivity
    field
  have h_pos_frac : 0 < 1 / ((1 + 2 * z) * (z + 1)) := by positivity
  calc (0 : ℝ)
      < 1 / ((1 + 2 * z) * (z + 1)) := h_pos_frac
    _ = 2 / (1 + 2 * z) - 1 / (z + 1) := h_f2.symm
    _ = 2 * (1 / z) / (1 / z + 2) + z * (1 / (z + 1) - 1 / z) := by
        rw [h_f1, h_alg]
        ring
    _ < Real.log (1 + 1 / z) + z * (1 / (z + 1) - 1 / z) :=
        add_lt_add_of_lt_of_le h_log_gt le_rfl
    _ = 1 * (Real.log (z + 1) - Real.log z) + z * (1 / (z + 1) - 1 / z) := by
        rw [h_log_eq, one_mul]

private lemma exists_unique_transc_root {Γ y : ℝ} (hΓ : 0 < Γ) (hy0 : 0 ≤ y)
    (hy_ineq : 1 - y ≥ transcRHS Γ y) :
    y < 1 ∧
    (∃! y_star : ℝ, 0 < y_star ∧ y_star < 1 ∧ 1 - y_star = transcRHS Γ y_star) ∧
    (∀ y_star : ℝ, 0 < y_star → y_star < 1 → 1 - y_star = transcRHS Γ y_star → y ≤ y_star) := by
  let ψ : ℝ → ℝ := fun t => t + transcG (Γ * t ^ 2)
  have hψ_eq : ∀ t : ℝ, ψ t = t + transcRHS Γ t := by
    intro t
    dsimp only [ψ]
    rw [transcRHS_eq_transcG hΓ]
  have hψ_cont : Continuous ψ :=
    continuous_id.add (continuous_transcG.comp (continuous_const.mul (continuous_pow 2)))
  have hψ_mono : StrictMonoOn ψ (Set.Ici 0) := by
    intro a ha b _ hab
    have ha0 : 0 ≤ a := ha
    have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith
    have hΓsq : Γ * a ^ 2 ≤ Γ * b ^ 2 := mul_le_mul_of_nonneg_left hsq hΓ.le
    have hG_le : transcG (Γ * a ^ 2) ≤ transcG (Γ * b ^ 2) :=
      strictMonoOn_transcG.monotoneOn
        (Set.mem_Ici.mpr (mul_nonneg hΓ.le (sq_nonneg a)))
        (Set.mem_Ici.mpr (mul_nonneg hΓ.le (sq_nonneg b))) hΓsq
    dsimp only [ψ]
    linarith
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ]
    rw [sq, mul_zero, mul_zero, transcG_of_nonpos le_rfl, add_zero]
  have hψ1 : 1 < ψ 1 := by
    have hGΓ : 0 < transcG Γ := transcG_pos hΓ
    have h1 : ψ 1 = 1 + transcG Γ := by
      dsimp only [ψ]
      rw [one_pow, mul_one]
    linarith
  have h_mem : (1 : ℝ) ∈ Set.Icc (ψ 0) (ψ 1) := ⟨by linarith, hψ1.le⟩
  obtain ⟨y_star, hy_icc, hy_eq1⟩ :=
    intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hψ_cont.continuousOn h_mem
  have hy_star_pos : 0 < y_star := by
    rcases hy_icc.1.eq_or_lt with h0 | hpos
    · exfalso
      rw [← h0, hψ0] at hy_eq1
      norm_num at hy_eq1
    · exact hpos
  have hy_star_lt1 : y_star < 1 := by
    rcases hy_icc.2.eq_or_lt with h1 | hlt
    · exfalso
      rw [h1] at hy_eq1
      linarith
    · exact hlt
  have hy_star_transc : 1 - y_star = transcRHS Γ y_star := by
    have h1 := hψ_eq y_star
    linarith
  have hy_le : y ≤ y_star := by
    have hψy_le : ψ y ≤ ψ y_star := by
      have h1 := hψ_eq y
      linarith
    by_contra! h_gt
    have h_lt : ψ y_star < ψ y := hψ_mono hy_icc.1 hy0 h_gt
    linarith
  have huniq : ∀ y' : ℝ, 0 < y' → y' < 1 → 1 - y' = transcRHS Γ y' → y' = y_star := by
    intro y' hy'_pos _ hy'_transc
    have hψy' : ψ y' = ψ y_star := by
      have h1 := hψ_eq y'
      linarith
    rcases lt_trichotomy y' y_star with hlt | heq | hgt
    · exfalso; linarith [hψ_mono hy'_pos.le hy_icc.1 hlt]
    · exact heq
    · exfalso; linarith [hψ_mono hy_icc.1 hy'_pos.le hgt]
  refine ⟨lt_of_le_of_lt hy_le hy_star_lt1,
    ⟨y_star, ⟨hy_star_pos, hy_star_lt1, hy_star_transc⟩, fun y' hy' => huniq y' hy'.1 hy'.2.1 hy'.2.2⟩,
    fun y' hy'_pos hy'_lt1 hy'_transc => by rw [huniq y' hy'_pos hy'_lt1 hy'_transc]; exact hy_le⟩

/-! ### 2. Abstract 3-term Hölder inequality via AM-GM optimization -/

private lemma am_gm_three {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    3 * (u * v * w) ≤ u ^ 3 + v ^ 3 + w ^ 3 := by
  have h_id : u ^ 3 + v ^ 3 + w ^ 3 - 3 * (u * v * w) =
      (1 / 2 : ℝ) * (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) := by ring
  have h_nn : 0 ≤ (1 / 2 : ℝ) * (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) := by
    positivity
  linarith

private lemma cbrt_rpow_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have h1 : ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 := by norm_num
  rw [h1, Real.rpow_one]

private lemma rpow_three_cbrt {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have h1 : ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 := by norm_num
  rw [h1, Real.rpow_one]

private lemma integral_pow_three_le_mul_three {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m k c g : α → ℝ}
    (hm : Integrable m μ) (hk : Integrable k μ) (hc : Integrable c μ) (hg : Integrable g μ)
    (h_ae : ∀ᵐ x ∂μ, 0 ≤ m x ∧ 0 ≤ k x ∧ 0 ≤ c x ∧ 0 ≤ g x ∧ (m x) ^ 3 ≤ k x * c x * g x) :
    (∫ x, m x ∂μ) ^ 3 ≤ (∫ x, k x ∂μ) * (∫ x, c x ∂μ) * (∫ x, g x ∂μ) := by
  let M : ℝ := ∫ x, m x ∂μ
  let K : ℝ := ∫ x, k x ∂μ
  let C : ℝ := ∫ x, c x ∂μ
  let G : ℝ := ∫ x, g x ∂μ
  have hM0 : 0 ≤ M := integral_nonneg_of_ae (h_ae.mono fun _ h => h.1)
  have hK0 : 0 ≤ K := integral_nonneg_of_ae (h_ae.mono fun _ h => h.2.1)
  have hC0 : 0 ≤ C := integral_nonneg_of_ae (h_ae.mono fun _ h => h.2.2.1)
  have hG0 : 0 ≤ G := integral_nonneg_of_ae (h_ae.mono fun _ h => h.2.2.2.1)
  have h_eps : ∀ ε : ℝ, 0 < ε → M ^ 3 ≤ (K + ε) * (C + ε) * (G + ε) := by
    intro ε hε
    let a : ℝ := (K + ε) ^ ((1 : ℝ) / 3)
    let b : ℝ := (C + ε) ^ ((1 : ℝ) / 3)
    let d : ℝ := (G + ε) ^ ((1 : ℝ) / 3)
    have ha : 0 < a := Real.rpow_pos_of_pos (by linarith) _
    have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
    have hd : 0 < d := Real.rpow_pos_of_pos (by linarith) _
    have ha3 : a ^ 3 = K + ε := cbrt_rpow_three (by linarith)
    have hb3 : b ^ 3 = C + ε := cbrt_rpow_three (by linarith)
    have hd3 : d ^ 3 = G + ε := cbrt_rpow_three (by linarith)
    have h_pt : m ≤ᵐ[μ] fun x => (a * b * d / 3) * (k x / a ^ 3 + c x / b ^ 3 + g x / d ^ 3) := by
      filter_upwards [h_ae] with x ⟨hmx, hkx, hcx, hgx, hcube⟩
      let u : ℝ := (k x) ^ ((1 : ℝ) / 3) / a
      let v : ℝ := (c x) ^ ((1 : ℝ) / 3) / b
      let w : ℝ := (g x) ^ ((1 : ℝ) / 3) / d
      have hu : 0 ≤ u := by positivity
      have hv : 0 ≤ v := by positivity
      have hw : 0 ≤ w := by positivity
      have hu3 : u ^ 3 = k x / a ^ 3 := by
        rw [div_pow, cbrt_rpow_three hkx]
      have hv3 : v ^ 3 = c x / b ^ 3 := by
        rw [div_pow, cbrt_rpow_three hcx]
      have hw3 : w ^ 3 = g x / d ^ 3 := by
        rw [div_pow, cbrt_rpow_three hgx]
      have h_amgm : 3 * (u * v * w) ≤ k x / a ^ 3 + c x / b ^ 3 + g x / d ^ 3 := by
        rw [← hu3, ← hv3, ← hw3]
        exact am_gm_three hu hv hw
      have h_prod : (u * v * w) * (a * b * d) = (k x * c x * g x) ^ ((1 : ℝ) / 3) := by
        have h_abc : (u * v * w) * (a * b * d) =
            (k x) ^ ((1 : ℝ) / 3) * (c x) ^ ((1 : ℝ) / 3) * (g x) ^ ((1 : ℝ) / 3) := by
          dsimp only [u, v, w]
          have ha0 : a ≠ 0 := ha.ne'
          have hb0 : b ≠ 0 := hb.ne'
          have hd0 : d ≠ 0 := hd.ne'
          field
        rw [h_abc, ← Real.mul_rpow hkx hcx, ← Real.mul_rpow (mul_nonneg hkx hcx) hgx]
      have hm_le : m x ≤ (k x * c x * g x) ^ ((1 : ℝ) / 3) := by
        calc m x = ((m x) ^ 3) ^ ((1 : ℝ) / 3) := (rpow_three_cbrt hmx).symm
          _ ≤ (k x * c x * g x) ^ ((1 : ℝ) / 3) :=
              Real.rpow_le_rpow (by positivity) hcube (by norm_num)
      calc m x
          ≤ (u * v * w) * (a * b * d) := by rwa [h_prod]
        _ = (a * b * d / 3) * (3 * (u * v * w)) := by ring
        _ ≤ (a * b * d / 3) * (k x / a ^ 3 + c x / b ^ 3 + g x / d ^ 3) :=
            mul_le_mul_of_nonneg_left h_amgm (by positivity)
    have h_int_sum1 : Integrable (fun x => k x / a ^ 3 + c x / b ^ 3) μ :=
      (hk.div_const (a ^ 3)).fun_add (hc.div_const (b ^ 3))
    have h_int_sum2 : Integrable (fun x => k x / a ^ 3 + c x / b ^ 3 + g x / d ^ 3) μ :=
      h_int_sum1.fun_add (hg.div_const (d ^ 3))
    have h_int_rhs : Integrable
        (fun x => (a * b * d / 3) * (k x / a ^ 3 + c x / b ^ 3 + g x / d ^ 3)) μ :=
      h_int_sum2.const_mul (a * b * d / 3)
    have hM_le_int : M ≤ ∫ x, (a * b * d / 3) * (k x / a ^ 3 + c x / b ^ 3 + g x / d ^ 3) ∂μ :=
      integral_mono_ae hm h_int_rhs h_pt
    have h_eval : (∫ x, (a * b * d / 3) * (k x / a ^ 3 + c x / b ^ 3 + g x / d ^ 3) ∂μ) =
        (a * b * d / 3) * (K / a ^ 3 + C / b ^ 3 + G / d ^ 3) := by
      rw [integral_const_mul, integral_add h_int_sum1 (hg.div_const (d ^ 3)),
        integral_add (hk.div_const (a ^ 3)) (hc.div_const (b ^ 3)),
        integral_div, integral_div, integral_div]
    have h_sum_le : K / a ^ 3 + C / b ^ 3 + G / d ^ 3 ≤ 3 := by
      rw [ha3, hb3, hd3]
      have h1 : K / (K + ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h2 : C / (C + ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h3 : G / (G + ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hM_le_abd : M ≤ a * b * d := by
      calc M ≤ (a * b * d / 3) * (K / a ^ 3 + C / b ^ 3 + G / d ^ 3) := by rwa [← h_eval]
        _ ≤ (a * b * d / 3) * 3 := mul_le_mul_of_nonneg_left h_sum_le (by positivity)
        _ = a * b * d := by ring
    calc M ^ 3 ≤ (a * b * d) ^ 3 := pow_le_pow_left₀ hM0 hM_le_abd 3
      _ = a ^ 3 * b ^ 3 * d ^ 3 := by ring
      _ = (K + ε) * (C + ε) * (G + ε) := by rw [ha3, hb3, hd3]
  by_contra! h_lt
  let S_coef : ℝ := K * C + K * G + C * G + K + C + G + 1
  have hS_pos : 0 < S_coef := by positivity
  let ε : ℝ := min 1 ((M ^ 3 - K * C * G) / (2 * S_coef))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (sub_pos.mpr h_lt) (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le2 : ε ≤ (M ^ 3 - K * C * G) / (2 * S_coef) := min_le_right _ _
  have hε2 : ε ^ 2 ≤ ε := by
    calc ε ^ 2 = ε * ε := sq ε
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hε_le1 hε_pos.le
      _ = ε := mul_one ε
  have hε3 : ε ^ 3 ≤ ε := by
    calc ε ^ 3 = ε ^ 2 * ε := by ring
      _ ≤ ε * 1 := mul_le_mul hε2 hε_le1 hε_pos.le (by positivity)
      _ = ε := mul_one ε
  have h_exp : (K + ε) * (C + ε) * (G + ε) ≤ K * C * G + ε * S_coef := by
    have h_id : (K + ε) * (C + ε) * (G + ε) - (K * C * G + ε * S_coef) =
        (ε ^ 2 - ε) * (K + C + G) + (ε ^ 3 - ε) := by
      dsimp only [S_coef]
      ring
    have h_term1 : (ε ^ 2 - ε) * (K + C + G) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  have h_mul_le : ε * S_coef ≤ (M ^ 3 - K * C * G) / 2 := by
    have h1 : ε * (2 * S_coef) ≤ M ^ 3 - K * C * G :=
      (le_div_iff₀ (by positivity)).mp hε_le2
    linarith
  have h_main := h_eps ε hε_pos
  linarith

/-! ### 3. Regular equipotential surface bounds on `RocheShell` -/

private lemma ae_mem_dom_on_surf (S : RocheShell) :
    ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)),
      ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)), x ∈ S.dom := by
  classical
  let f₀ : Point3 → ℝ := fun x => if x ∈ S.dom then 0 else 1
  have hf₀_nn : ∀ x, 0 ≤ f₀ x := by
    intro x
    dsimp only [f₀]
    split_ifs <;> norm_num
  have hband_eq : {x ∈ S.dom | S.Φ₀ < S.Φ_eff x ∧ S.Φ_eff x < S.Φ_L} = S.dom :=
    domBand_eq_dom S
  have hf₀_eqOn : Set.EqOn (fun _ : Point3 => (0 : ℝ)) f₀ S.dom := by
    intro x hx
    dsimp only [f₀]
    exact (ite_eq_left hx).symm
  have hf₀_int : IntegrableOn f₀ {x ∈ S.dom | S.Φ₀ < S.Φ_eff x ∧ S.Φ_eff x < S.Φ_L} volume := by
    rw [hband_eq]
    exact integrableOn_zero.congr_fun hf₀_eqOn S.isOpen_dom.measurableSet
  have hf₀_vol_zero : ∫ x in {x ∈ S.dom | S.Φ₀ < S.Φ_eff x ∧ S.Φ_eff x < S.Φ_L}, f₀ x = 0 := by
    rw [hband_eq, setIntegral_congr_fun S.isOpen_dom.measurableSet hf₀_eqOn.symm,
      MeasureTheory.integral_zero]
  obtain ⟨hf₀_surf_ae, hf₀_ii, hf₀_coarea⟩ := lemma_1_coarea_div_grad S le_rfl S.hΦ.le le_rfl f₀ hf₀_int
  let I₀ : ℝ → ℝ := fun φ => ∫ x in S.surf φ, f₀ x / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)
  have hI₀_nn : ∀ φ, 0 ≤ I₀ φ := fun φ =>
    MeasureTheory.integral_nonneg fun x => div_nonneg (hf₀_nn x) (norm_nonneg _)
  have hI₀_int_zero : ∫ φ in S.Φ₀..S.Φ_L, I₀ φ = 0 := by
    dsimp only [I₀]
    rw [← hf₀_coarea]
    exact hf₀_vol_zero
  have hI₀_ae_ioc : I₀ =ᵐ[volume.restrict (Set.Ioc S.Φ₀ S.Φ_L)] 0 := by
    refine (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae S.hΦ.le ?_ hf₀_ii).mp
      hI₀_int_zero
    exact Eventually.of_forall fun φ => hI₀_nn φ
  have hI₀_ae : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)), I₀ φ = 0 := by
    rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    exact hI₀_ae_ioc.mono fun _ h => h
  filter_upwards [hI₀_ae, hf₀_surf_ae, S.ae_regular] with φ hI0 hsurf_int hreg
  have h_integrand_nn : 0 ≤ fun x => f₀ x / ‖grad3 S.Φ_eff x‖ :=
    fun x => div_nonneg (hf₀_nn x) (norm_nonneg _)
  have h_ae_zero : (fun x => f₀ x / ‖grad3 S.Φ_eff x‖) =ᵐ[(S.σ φ).restrict (S.surf φ)] 0 :=
    (integral_eq_zero_iff_of_nonneg h_integrand_nn hsurf_int).mp hI0
  filter_upwards [h_ae_zero, hreg] with x hx0 hx_reg
  change f₀ x / ‖grad3 S.Φ_eff x‖ = 0 at hx0
  have hnorm_ne : ‖grad3 S.Φ_eff x‖ ≠ 0 := norm_ne_zero_iff.mpr hx_reg
  have hf₀_x : f₀ x = 0 := by
    rcases div_eq_zero_iff.mp hx0 with h1 | h2
    · exact h1
    · exact absurd h2 hnorm_ne
  by_contra hx_not_dom
  have h1 : f₀ x = 1 := ite_eq_right hx_not_dom
  linarith

private lemma integrableOn_adv_energy (S : RocheShell) (F : SteadyFlow S)
    {φ : ℝ} (hφ : φ ∈ Set.Icc S.Φ₀ S.Φ_L) :
    IntegrableOn (fun x => F.ρ x * F.u_n x * ((1 / 2 : ℝ) * ‖F.u x‖ ^ 2 + F.h x))
      (S.surf φ) (S.σ φ) := by
  have hJE := F.hJE_trace φ hφ
  have hJm : IntegrableOn (fun x => φ * inner ℝ (F.ρ x • F.u x) (outwardNormal S.Φ_eff x))
      (S.surf φ) (S.σ φ) := (F.hJm_trace φ hφ).const_mul φ
  have hFn := F.hFnonadv_trace φ hφ
  have hsub := (hJE.fun_sub hJm).fun_sub hFn
  refine hsub.congr_fun ?_ (S.measurableSet_surf φ hφ)
  intro x hx
  have hΦx : S.Φ_eff x = φ := S.Φ_on_surf φ hφ x hx
  simp only [SteadyFlow.u_n, inner_add_left, real_inner_smul_left, hΦx]
  ring

private lemma kin_flux_le_two_F_tot (S : RocheShell) (F : SteadyFlow S)
    {φ : ℝ} (hφ : φ ∈ Set.Icc S.Φ₀ S.Φ_L)
    (hreg : ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)), grad3 S.Φ_eff x ≠ 0)
    (hun : ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)), 0 ≤ F.u_n x)
    (hnonadv : 0 ≤ F.F_nonadv φ) :
    ∫ x in S.surf φ, F.ρ x * (F.u_n x) ^ 3 ∂(S.σ φ) ≤ 2 * F.F_tot φ := by
  have hadv_int := integrableOn_adv_energy S F hφ
  have hFn_int := F.hFnonadv_trace φ hφ
  have hkin_int : IntegrableOn (fun x => F.ρ x * (F.u_n x) ^ 3) (S.surf φ) (S.σ φ) :=
    F.hKin_trace φ hφ
  have h2adv_int : IntegrableOn
      (fun x => 2 * (F.ρ x * F.u_n x * ((1 / 2 : ℝ) * ‖F.u x‖ ^ 2 + F.h x)))
      (S.surf φ) (S.σ φ) := hadv_int.const_mul 2
  have h_ae_le : (fun x => F.ρ x * (F.u_n x) ^ 3) ≤ᵐ[(S.σ φ).restrict (S.surf φ)]
      (fun x => 2 * (F.ρ x * F.u_n x * ((1 / 2 : ℝ) * ‖F.u x‖ ^ 2 + F.h x))) := by
    filter_upwards [hreg, hun] with x hx_reg hx_un
    have hun_le_norm : F.u_n x ≤ ‖F.u x‖ := by
      calc F.u_n x = inner ℝ (F.u x) (outwardNormal S.Φ_eff x) := rfl
        _ ≤ ‖F.u x‖ * ‖outwardNormal S.Φ_eff x‖ := real_inner_le_norm _ _
        _ = ‖F.u x‖ * 1 := by rw [norm_outwardNormal hx_reg]
        _ = ‖F.u x‖ := mul_one _
    have hun_sq : (F.u_n x) ^ 2 ≤ ‖F.u x‖ ^ 2 :=
      pow_le_pow_left₀ hx_un hun_le_norm 2
    have hρu_nn : 0 ≤ F.ρ x * F.u_n x := mul_nonneg (F.hρ_pos x).le hx_un
    have hh_nn : 0 ≤ F.h x := F.hh_nonneg x
    calc F.ρ x * (F.u_n x) ^ 3
        = (F.ρ x * F.u_n x) * (F.u_n x) ^ 2 := by ring
      _ ≤ (F.ρ x * F.u_n x) * (‖F.u x‖ ^ 2 + 2 * F.h x) :=
          mul_le_mul_of_nonneg_left (by linarith) hρu_nn
      _ = 2 * (F.ρ x * F.u_n x * ((1 / 2 : ℝ) * ‖F.u x‖ ^ 2 + F.h x)) := by ring
  have h_int_le : (∫ x in S.surf φ, F.ρ x * (F.u_n x) ^ 3 ∂(S.σ φ)) ≤
      2 * ∫ x in S.surf φ, F.ρ x * F.u_n x * ((1 / 2 : ℝ) * ‖F.u x‖ ^ 2 + F.h x) ∂(S.σ φ) := by
    calc (∫ x in S.surf φ, F.ρ x * (F.u_n x) ^ 3 ∂(S.σ φ))
        ≤ ∫ x in S.surf φ, 2 * (F.ρ x * F.u_n x * ((1 / 2 : ℝ) * ‖F.u x‖ ^ 2 + F.h x)) ∂(S.σ φ) :=
          setIntegral_mono_ae_restrict hkin_int h2adv_int h_ae_le
      _ = 2 * ∫ x in S.surf φ, F.ρ x * F.u_n x * ((1 / 2 : ℝ) * ‖F.u x‖ ^ 2 + F.h x) ∂(S.σ φ) :=
          integral_const_mul 2 _
  have hFtot_split : F.F_tot φ =
      (∫ x in S.surf φ, F.ρ x * F.u_n x * ((1 / 2 : ℝ) * ‖F.u x‖ ^ 2 + F.h x) ∂(S.σ φ)) +
      F.F_nonadv φ := by
    unfold SteadyFlow.F_tot SteadyFlow.F_nonadv
    exact integral_add hadv_int hFn_int
  linarith

/-! ### 4. Separation of variables via convex partition (no continuity of `C_tilde` needed) -/

private noncomputable def odeH (m b E : ℝ) : ℝ :=
  E / m - (b / m ^ 2) * Real.log (m * E + b)

private noncomputable def odeH' (m b E : ℝ) : ℝ :=
  E / (m * E + b)

private lemma odeH'_pos {m b x : ℝ} (hm : 0 < m) (hb : 0 < b) (hx : 0 < x) :
    0 < odeH' m b x := by
  unfold odeH'
  positivity

private lemma odeH'_nonneg {m b x : ℝ} (hm : 0 < m) (hb : 0 < b) (hx : 0 ≤ x) :
    0 ≤ odeH' m b x := by
  unfold odeH'
  positivity

private lemma odeH'_mono {m b x y : ℝ} (hm : 0 < m) (hb : 0 < b) (hx : 0 ≤ x) (hxy : x ≤ y) :
    odeH' m b x ≤ odeH' m b y := by
  unfold odeH'
  have hy : 0 ≤ y := hx.trans hxy
  have hdx : 0 < m * x + b := by positivity
  have hdy : 0 < m * y + b := by positivity
  rw [div_le_div_iff₀ hdx hdy]
  nlinarith

private lemma hasDerivAt_odeH {m b x : ℝ} (hm : 0 < m) (hb : 0 < b) (hx : 0 ≤ x) :
    HasDerivAt (odeH m b) (odeH' m b x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t / m) (1 / m) x :=
    (hasDerivAt_id' x).div_const m
  have h2 : HasDerivAt (fun t : ℝ => m * t + b) (m * 1) x :=
    ((hasDerivAt_id' x).const_mul m).add_const b
  have hden_pos : 0 < m * x + b := by positivity
  have h3 : HasDerivAt (fun t : ℝ => Real.log (m * t + b)) ((m * 1) / (m * x + b)) x :=
    h2.log hden_pos.ne'
  have h4 : HasDerivAt (fun t : ℝ => (b / m ^ 2) * Real.log (m * t + b))
      ((b / m ^ 2) * ((m * 1) / (m * x + b))) x :=
    h3.const_mul (b / m ^ 2)
  have hsub : HasDerivAt (odeH m b) (1 / m - (b / m ^ 2) * ((m * 1) / (m * x + b))) x :=
    h1.sub h4
  have hderiv_eq : 1 / m - (b / m ^ 2) * ((m * 1) / (m * x + b)) = odeH' m b x := by
    unfold odeH'
    have hm0 : m ≠ 0 := hm.ne'
    have hd0 : m * x + b ≠ 0 := hden_pos.ne'
    field
  rwa [hderiv_eq] at hsub

private lemma continuousOn_odeH {m b : ℝ} (hm : 0 < m) (hb : 0 < b) :
    ContinuousOn (odeH m b) (Set.Ici 0) :=
  fun _ hx => (hasDerivAt_odeH hm hb hx).continuousAt.continuousWithinAt

private lemma odeH_sub_ge {m b c a : ℝ} (hm : 0 < m) (hb : 0 < b) (hc : 0 ≤ c) (hca : c ≤ a) :
    odeH' m b c * (a - c) ≤ odeH m b a - odeH m b c := by
  have hderiv : ∀ x ∈ Set.uIcc c a, HasDerivAt (odeH m b) (odeH' m b x) x := by
    rw [Set.uIcc_of_le hca]
    intro x hx
    exact hasDerivAt_odeH hm hb (hc.trans hx.1)
  have hcont' : ContinuousOn (odeH' m b) (Set.Icc c a) := by
    unfold odeH'
    refine continuousOn_id.div₀ ((continuousOn_const.mul continuousOn_id).add continuousOn_const) ?_
    intro x hx
    have h0 : 0 ≤ x := hc.trans hx.1
    positivity
  have hint' : IntervalIntegrable (odeH' m b) volume c a :=
    hcont'.intervalIntegrable_of_Icc hca
  have hftc : ∫ x in c..a, odeH' m b x = odeH m b a - odeH m b c :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint'
  have hmono : (∫ _ in c..a, odeH' m b c) ≤ ∫ x in c..a, odeH' m b x :=
    intervalIntegral.integral_mono_on hca intervalIntegrable_const hint'
      (fun _ hx => odeH'_mono hm hb hc hx.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
  linarith

private lemma odeH_mono {m b c a : ℝ} (hm : 0 < m) (hb : 0 < b) (hc : 0 ≤ c) (hca : c ≤ a) :
    odeH m b c ≤ odeH m b a := by
  have h1 := odeH_sub_ge hm hb hc hca
  have h2 : 0 ≤ odeH' m b c * (a - c) :=
    mul_nonneg (odeH'_nonneg hm hb hc) (sub_nonneg.mpr hca)
  linarith

private lemma telescope_lower_bound (f : ℕ → ℝ) (c : ℝ) (N : ℕ)
    (hstep : ∀ k < N, c ≤ f k - f (k + 1)) :
    (N : ℝ) * c ≤ f 0 - f N := by
  induction N with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_self]
  | succ n ih =>
    have h1 : (n : ℝ) * c ≤ f 0 - f n := ih (fun k hk => hstep k (by omega))
    have h2 : c ≤ f n - f (n + 1) := hstep n (by omega)
    push_cast
    linarith

private lemma ode_separation_bound {Φ₀ Φ_L m b : ℝ} {E C : ℝ → ℝ}
    (hΦ : Φ₀ < Φ_L) (hm : 0 < m) (hb : 0 < b)
    (hE_cont : ContinuousOn E (Set.Icc Φ₀ Φ_L))
    (hE_nonneg : ∀ φ ∈ Set.Icc Φ₀ Φ_L, 0 ≤ E φ)
    (hE_pos : ∀ φ ∈ Set.Icc Φ₀ Φ_L, φ < Φ_L → 0 < E φ)
    (hC_ii : IntervalIntegrable C volume Φ₀ Φ_L)
    (hC_nonneg : ∀ φ, 0 ≤ C φ)
    (hE_diff : ∀ {φ₁ φ₂ : ℝ}, Φ₀ ≤ φ₁ → φ₁ ≤ φ₂ → φ₂ ≤ Φ_L →
      E φ₁ - E φ₂ = m * (φ₂ - φ₁) + ∫ s in φ₁..φ₂, C s)
    (hC_ge : ∀ᵐ φ ∂(volume.restrict (Set.Ioo Φ₀ Φ_L)), b / E φ ≤ C φ) :
    Φ_L - Φ₀ ≤ odeH m b (E Φ₀) - odeH m b 0 := by
  have hE_anti : ∀ {φ₁ φ₂ : ℝ}, Φ₀ ≤ φ₁ → φ₁ ≤ φ₂ → φ₂ ≤ Φ_L → E φ₂ ≤ E φ₁ := by
    intro φ₁ φ₂ h1 h12 h2
    have hdiff := hE_diff h1 h12 h2
    have hint_nn : 0 ≤ ∫ s in φ₁..φ₂, C s :=
      intervalIntegral.integral_nonneg_of_forall h12 (fun _ => hC_nonneg _)
    have hm_nn : 0 ≤ m * (φ₂ - φ₁) := mul_nonneg hm.le (sub_nonneg.mpr h12)
    linarith
  have hC_ge_icc : ∀ᵐ φ ∂(volume.restrict (Set.Icc Φ₀ Φ_L)), b / E φ ≤ C φ := by
    rwa [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
  have h_sub_step : ∀ {t₁ t₂ : ℝ}, Φ₀ ≤ t₁ → t₁ ≤ t₂ → t₂ < Φ_L →
      (m + b / E t₁) * (t₂ - t₁) ≤ E t₁ - E t₂ := by
    intro t₁ t₂ ht1 ht12 ht2
    have ht2_le : t₂ ≤ Φ_L := ht2.le
    have hdiff := hE_diff ht1 ht12 ht2_le
    have hC_sub_ii : IntervalIntegrable C volume t₁ t₂ := by
      refine hC_ii.mono_set ?_
      rw [Set.uIcc_of_le ht12, Set.uIcc_of_le hΦ.le]
      exact Set.Icc_subset_Icc ht1 ht2_le
    have hEt1_pos : 0 < E t₁ := hE_pos t₁ ⟨ht1, ht12.trans ht2_le⟩ (ht12.trans_lt ht2)
    have h_ae_sub : (fun _ : ℝ => b / E t₁) ≤ᵐ[volume.restrict (Set.Icc t₁ t₂)] C := by
      have h_mem : ∀ᵐ s ∂(volume.restrict (Set.Icc t₁ t₂)), s ∈ Set.Icc t₁ t₂ :=
        ae_restrict_mem measurableSet_Icc
      have h_c : ∀ᵐ s ∂(volume.restrict (Set.Icc t₁ t₂)), b / E s ≤ C s :=
        ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc ht1 ht2_le) hC_ge_icc
      filter_upwards [h_mem, h_c] with s hs hcs
      have hEs_pos : 0 < E s := hE_pos s ⟨ht1.trans hs.1, hs.2.trans ht2_le⟩ (hs.2.trans_lt ht2)
      have hEs_le : E s ≤ E t₁ := hE_anti ht1 hs.1 (hs.2.trans ht2_le)
      have h_div : b / E t₁ ≤ b / E s := by
        rw [div_le_div_iff₀ hEt1_pos hEs_pos]
        nlinarith
      exact h_div.trans hcs
    have hint_le : (∫ _ in t₁..t₂, b / E t₁) ≤ ∫ s in t₁..t₂, C s :=
      intervalIntegral.integral_mono_ae_restrict ht12 intervalIntegrable_const hC_sub_ii h_ae_sub
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    linarith
  have h_eps_bound : ∀ ε : ℝ, 0 < ε → ε < Φ_L - Φ₀ →
      (Φ_L - Φ₀) - ε ≤ odeH m b (E Φ₀) - odeH m b (E (Φ_L - ε)) := by
    intro ε hε_pos hε_lt
    let Φ₁ : ℝ := Φ_L - ε
    have hΦ₀₁ : Φ₀ < Φ₁ := by dsimp only [Φ₁]; linarith
    have hΦ₁L : Φ₁ < Φ_L := by dsimp only [Φ₁]; linarith
    have hK_sub : Set.Icc Φ₀ Φ₁ ⊆ Set.Icc Φ₀ Φ_L := Set.Icc_subset_Icc le_rfl hΦ₁L.le
    let q : ℝ → ℝ := fun t => odeH' m b (E t)
    have hE_cont_K : ContinuousOn E (Set.Icc Φ₀ Φ₁) := hE_cont.mono hK_sub
    have hq_cont : ContinuousOn q (Set.Icc Φ₀ Φ₁) := by
      dsimp only [q, odeH']
      refine hE_cont_K.div₀ ((continuousOn_const.mul hE_cont_K).add continuousOn_const) ?_
      intro t ht
      have hEt_nn : 0 ≤ E t := hE_nonneg t (hK_sub ht)
      positivity
    have hq_unif : UniformContinuousOn q (Set.Icc Φ₀ Φ₁) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hq_cont
    have hEΦ₁_pos : 0 < E Φ₁ := hE_pos Φ₁ ⟨hΦ₀₁.le, hΦ₁L.le⟩ hΦ₁L
    have hqΦ₁_pos : 0 < q Φ₁ := odeH'_pos hm hb hEΦ₁_pos
    have hq_ge : ∀ t ∈ Set.Icc Φ₀ Φ₁, q Φ₁ ≤ q t := by
      intro t ht
      exact odeH'_mono hm hb hEΦ₁_pos.le (hE_anti ht.1 ht.2 hΦ₁L.le)
    have h_delta_bound : ∀ δ : ℝ, 0 < δ → δ < 1 →
        (1 - δ) * (Φ₁ - Φ₀) ≤ odeH m b (E Φ₀) - odeH m b (E Φ₁) := by
      intro δ hδ_pos _
      obtain ⟨r, hr_pos, hr_unif⟩ :=
        Metric.uniformContinuousOn_iff.mp hq_unif (δ * q Φ₁) (mul_pos hδ_pos hqΦ₁_pos)
      obtain ⟨N, hN_gt⟩ := exists_nat_gt ((Φ₁ - Φ₀) / r)
      have hL_pos : 0 < Φ₁ - Φ₀ := sub_pos.mpr hΦ₀₁
      have hN_real_pos : 0 < (N : ℝ) := lt_trans (div_pos hL_pos hr_pos) hN_gt
      have hN_ne : (N : ℝ) ≠ 0 := hN_real_pos.ne'
      let h : ℝ := (Φ₁ - Φ₀) / (N : ℝ)
      have hh_pos : 0 < h := div_pos hL_pos hN_real_pos
      have hh_lt_r : h < r := by
        dsimp only [h]
        rw [div_lt_iff₀ hN_real_pos]
        have h1 : Φ₁ - Φ₀ < (N : ℝ) * r := (div_lt_iff₀ hr_pos).mp hN_gt
        linarith
      let t : ℕ → ℝ := fun k => Φ₀ + (k : ℝ) * h
      have ht0 : t 0 = Φ₀ := by
        dsimp only [t]
        rw [Nat.cast_zero, zero_mul, add_zero]
      have htN : t N = Φ₁ := by
        dsimp only [t, h]
        field
      have ht_mem : ∀ k : ℕ, k ≤ N → t k ∈ Set.Icc Φ₀ Φ₁ := by
        intro k hk
        have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
        refine ⟨?_, ?_⟩
        · dsimp only [t]
          have hkh_nn : 0 ≤ (k : ℝ) * h := mul_nonneg hk_nn hh_pos.le
          linarith
        · calc t k = Φ₀ + (k : ℝ) * h := rfl
            _ ≤ Φ₀ + (N : ℝ) * h :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right hk_le hh_pos.le)
            _ = t N := rfl
            _ = Φ₁ := htN
      have ht_step : ∀ k : ℕ, t (k + 1) - t k = h := by
        intro k
        dsimp only [t]
        push_cast
        ring
      have h_term : ∀ k < N,
          (1 - δ) * h ≤ odeH m b (E (t k)) - odeH m b (E (t (k + 1))) := by
        intro k hk_lt
        have hk_le : k ≤ N := hk_lt.le
        have hk1_le : k + 1 ≤ N := hk_lt
        have htk_mem : t k ∈ Set.Icc Φ₀ Φ₁ := ht_mem k hk_le
        have htk1_mem : t (k + 1) ∈ Set.Icc Φ₀ Φ₁ := ht_mem (k + 1) hk1_le
        have htk_le_tk1 : t k ≤ t (k + 1) := by
          have hst := ht_step k
          linarith
        have hdist_lt : dist (t k) (t (k + 1)) < r := by
          rw [dist_comm, Real.dist_eq, ht_step k, abs_of_pos hh_pos]
          exact hh_lt_r
        have hq_dist : dist (q (t k)) (q (t (k + 1))) < δ * q Φ₁ :=
          hr_unif (t k) htk_mem (t (k + 1)) htk1_mem hdist_lt
        rw [Real.dist_eq] at hq_dist
        have hq_diff : q (t k) - q (t (k + 1)) ≤ δ * q (t k) := by
          have h1 : q (t k) - q (t (k + 1)) ≤ |q (t k) - q (t (k + 1))| := le_abs_self _
          have h2 : δ * q Φ₁ ≤ δ * q (t k) :=
            mul_le_mul_of_nonneg_left (hq_ge (t k) htk_mem) hδ_pos.le
          linarith
        have hq_lower : (1 - δ) * q (t k) ≤ q (t (k + 1)) := by linarith
        have hE_step : (m + b / E (t k)) * h ≤ E (t k) - E (t (k + 1)) := by
          rw [← ht_step k]
          exact h_sub_step htk_mem.1 htk_le_tk1 (htk1_mem.2.trans_lt hΦ₁L)
        have hEtk1_nn : 0 ≤ E (t (k + 1)) := hE_nonneg (t (k + 1)) (hK_sub htk1_mem)
        have hEtk1_le_tk : E (t (k + 1)) ≤ E (t k) :=
          hE_anti htk_mem.1 htk_le_tk1 (htk1_mem.2.trans hΦ₁L.le)
        have hH_step : q (t (k + 1)) * (E (t k) - E (t (k + 1))) ≤
            odeH m b (E (t k)) - odeH m b (E (t (k + 1))) :=
          odeH_sub_ge hm hb hEtk1_nn hEtk1_le_tk
        have hEtk_pos : 0 < E (t k) :=
          hE_pos (t k) (hK_sub htk_mem) (htk_mem.2.trans_lt hΦ₁L)
        have hq_inv : q (t k) * (m + b / E (t k)) = 1 := by
          dsimp only [q, odeH']
          have hE0 : E (t k) ≠ 0 := hEtk_pos.ne'
          have hden0 : m * E (t k) + b ≠ 0 := by positivity
          field
        have hmb_nn : 0 ≤ (m + b / E (t k)) * h := by positivity
        calc (1 - δ) * h
            = (1 - δ) * (q (t k) * (m + b / E (t k))) * h := by rw [hq_inv, mul_one]
          _ = ((1 - δ) * q (t k)) * ((m + b / E (t k)) * h) := by ring
          _ ≤ q (t (k + 1)) * (E (t k) - E (t (k + 1))) :=
              mul_le_mul hq_lower hE_step hmb_nn (odeH'_nonneg hm hb hEtk1_nn)
          _ ≤ odeH m b (E (t k)) - odeH m b (E (t (k + 1))) := hH_step
      have h_tel := telescope_lower_bound (fun k => odeH m b (E (t k))) ((1 - δ) * h) N h_term
      rw [ht0, htN] at h_tel
      have h_lhs : (N : ℝ) * ((1 - δ) * h) = (1 - δ) * (Φ₁ - Φ₀) := by
        dsimp only [h]
        field
      rwa [h_lhs] at h_tel
    by_contra! h_lt
    let Δ : ℝ := Φ₁ - Φ₀
    let A : ℝ := odeH m b (E Φ₀) - odeH m b (E Φ₁)
    have hΔ_pos : 0 < Δ := sub_pos.mpr hΦ₀₁
    have hA_nn : 0 ≤ A := by
      dsimp only [A]
      have h1 : odeH m b (E Φ₁) ≤ odeH m b (E Φ₀) :=
        odeH_mono hm hb hEΦ₁_pos.le (hE_anti le_rfl hΦ₀₁.le hΦ₁L.le)
      linarith
    have hA_lt : A < Δ := by
      have h_eq : Φ_L - Φ₀ - ε = Δ := by dsimp only [Δ, Φ₁]; ring
      dsimp only [A, Φ₁]
      rwa [← h_eq]
    let δ : ℝ := (Δ - A) / (2 * Δ)
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hA_lt) (by positivity)
    have hδ_lt1 : δ < 1 := by
      dsimp only [δ]
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have h_app : (1 - δ) * Δ ≤ A := h_delta_bound δ hδ_pos hδ_lt1
    have h_eval_d : (1 - δ) * Δ = (Δ + A) / 2 := by
      dsimp only [δ]
      have hΔ_ne : Δ ≠ 0 := hΔ_pos.ne'
      field
    linarith
  have hHE_cont : ContinuousOn (fun φ => odeH m b (E φ)) (Set.Icc Φ₀ Φ_L) :=
    (continuousOn_odeH hm hb).comp' hE_cont (fun φ hφ => hE_nonneg φ hφ)
  have h_lim : Φ_L - Φ₀ ≤ odeH m b (E Φ₀) - odeH m b (E Φ_L) := by
    by_contra! h_lt
    let η : ℝ := ((Φ_L - Φ₀) - (odeH m b (E Φ₀) - odeH m b (E Φ_L))) / 3
    have hη_pos : 0 < η := div_pos (sub_pos.mpr h_lt) (by norm_num)
    obtain ⟨r, hr_pos, hr_cont⟩ :=
      Metric.continuousOn_iff.mp hHE_cont Φ_L ⟨hΦ.le, le_rfl⟩ η hη_pos
    let ε : ℝ := min ((Φ_L - Φ₀) / 2) (min (r / 2) η)
    have hL_pos : 0 < Φ_L - Φ₀ := sub_pos.mpr hΦ
    have hε_pos : 0 < ε :=
      lt_min (by positivity) (lt_min (by positivity) hη_pos)
    have hε_lt_L : ε < Φ_L - Φ₀ :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε_lt_r : ε < r :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
    have hε_le_η : ε ≤ η :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hφ_mem : Φ_L - ε ∈ Set.Icc Φ₀ Φ_L := ⟨by linarith, by linarith⟩
    have hdist : dist (Φ_L - ε) Φ_L < r := by
      have h_sub_eq : (Φ_L - ε) - Φ_L = -ε := by ring
      rw [Real.dist_eq, h_sub_eq, abs_neg, abs_of_pos hε_pos]
      exact hε_lt_r
    have hH_close : dist (odeH m b (E (Φ_L - ε))) (odeH m b (E Φ_L)) < η :=
      hr_cont (Φ_L - ε) hφ_mem hdist
    rw [Real.dist_eq] at hH_close
    have hH_diff : odeH m b (E Φ_L) - odeH m b (E (Φ_L - ε)) < η := by
      have h1 := (abs_lt.mp hH_close).1
      linarith
    have h_eb := h_eps_bound ε hε_pos hε_lt_L
    dsimp only [η] at hH_diff hε_le_η
    linarith
  have h0_le_HL : odeH m b 0 ≤ odeH m b (E Φ_L) :=
    odeH_mono hm hb le_rfl (hE_nonneg Φ_L ⟨hΦ.le, le_rfl⟩)
  linarith

/-! ### 5. Main Theorems 1(1) and 1(3) -/

/-- **Theorem 1(1) (Exact 3D Roche–Gauss–Hölder transcendental escape law):**
Under steady monotone ascent `(H1.1)`, non-negative interior non-advective flux `(H1.2)`,
non-negative exit budget `(H1.3)`, `G_grav(Φ_L) > 0`, `Mdot ≥ 0`, `E_in > 0`, and quadratic
cooling floor `Λ_cool ≥ Λ₀ ρ²` (`Λ₀ > 0`), the dimensionless efficiency `y = Mdot ΔΦ / E_in`
lies in `[0, 1)`, satisfies `1 - y ≥ Γ_3D y² ln(1 + 1/(Γ_3D y²))`, and obeys `y ≤ y_*(Γ_3D)`
where `y_*(Γ_3D) ∈ (0, 1)` is the unique root of the transcendental equation. -/
theorem thm_1_part1_transcendental (S : RocheShell) (F : SteadyFlow S)
    {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀)
    (hG_pos : 0 < S.G_grav S.Φ_L)
    (hMdot : 0 ≤ F.Mdot)
    (hEin : 0 < F.E_in)
    (hcool : ∀ x ∈ S.dom, Λ₀ * (F.ρ x) ^ 2 ≤ F.Λ_cool x)
    (hH11 : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)),
      ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)), 0 ≤ F.u_n x)
    (hH12 : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)), 0 ≤ F.F_nonadv φ)
    (hH13 : 0 ≤ F.F_tot S.Φ_L) :
    0 ≤ F.dimY ∧ F.dimY < 1 ∧
    1 - F.dimY ≥ transcRHS (F.gamma3D Λ₀) F.dimY ∧
    (∃! y_star : ℝ, 0 < y_star ∧ y_star < 1 ∧
      1 - y_star = transcRHS (F.gamma3D Λ₀) y_star) ∧
    (∀ y_star : ℝ, 0 < y_star → y_star < 1 →
      1 - y_star = transcRHS (F.gamma3D Λ₀) y_star → F.dimY ≤ y_star) := by
  have hdPhi : 0 < S.dPhi := sub_pos.mpr S.hΦ
  have hG_law_L := lemma_1_gauss_law S ⟨S.hΦ.le, le_rfl⟩ S.ae_regular_endpoints.2
  have hGmax_pos : 0 < S.G_max := lt_of_lt_of_le hG_pos hG_law_L.2.1
  have hΓ_pos : 0 < F.gamma3D Λ₀ := by
    unfold SteadyFlow.gamma3D
    positivity
  have hdimY_nn : 0 ≤ F.dimY := by
    unfold SteadyFlow.dimY
    positivity
  have h_transc_ineq : 1 - F.dimY ≥ transcRHS (F.gamma3D Λ₀) F.dimY := by
    rcases hMdot.eq_or_lt with hM0 | hM_pos
    · have hY0 : F.dimY = 0 := by
        unfold SteadyFlow.dimY
        rw [← hM0, zero_mul, zero_div]
      rw [hY0]
      have hRHS0 : transcRHS (F.gamma3D Λ₀) 0 = 0 := by
        unfold transcRHS
        exact ite_eq_left (by ring)
      rw [hRHS0]
      norm_num
    · have hband_eq : {x ∈ S.dom | S.Φ₀ < S.Φ_eff x ∧ S.Φ_eff x < S.Φ_L} = S.dom :=
        domBand_eq_dom S
      have hQ_band_int :
          IntegrableOn F.Q_abs {x ∈ S.dom | S.Φ₀ < S.Φ_eff x ∧ S.Φ_eff x < S.Φ_L} volume := by
        rw [hband_eq]; exact F.hQ_int
      have hΛ_band_int :
          IntegrableOn F.Λ_cool {x ∈ S.dom | S.Φ₀ < S.Φ_eff x ∧ S.Φ_eff x < S.Φ_L} volume := by
        rw [hband_eq]; exact F.hΛ_int
      obtain ⟨_, hQ_ii, hQ_coarea⟩ := lemma_1_coarea_div_grad S le_rfl S.hΦ.le le_rfl F.Q_abs hQ_band_int
      obtain ⟨hC_surf_ae, hC_ii, _⟩ := lemma_1_coarea_div_grad S le_rfl S.hΦ.le le_rfl F.Λ_cool hΛ_band_int
      have hQ_ii' : IntervalIntegrable F.Q_tilde volume S.Φ₀ S.Φ_L := hQ_ii
      have hC_ii' : IntervalIntegrable F.C_tilde volume S.Φ₀ S.Φ_L := hC_ii
      have hPXUV_eq : F.P_XUV = ∫ φ in S.Φ₀..S.Φ_L, F.Q_tilde φ := by
        unfold SteadyFlow.P_XUV SteadyFlow.Q_tilde
        rw [← hband_eq]
        exact hQ_coarea
      have hQ_nn : ∀ φ : ℝ, 0 ≤ F.Q_tilde φ := fun φ =>
        MeasureTheory.integral_nonneg fun x => div_nonneg (F.hQ_nonneg x) (norm_nonneg _)
      have hC_nn : ∀ φ : ℝ, 0 ≤ F.C_tilde φ := fun φ =>
        MeasureTheory.integral_nonneg fun x => div_nonneg (F.hΛ_nonneg x) (norm_nonneg _)
      let E : ℝ → ℝ := fun φ => F.E_in - F.Mdot * (φ - S.Φ₀) - ∫ s in S.Φ₀..φ, F.C_tilde s
      have hE_Φ₀ : E S.Φ₀ = F.E_in := by
        dsimp only [E]
        rw [sub_self, mul_zero, sub_zero, intervalIntegral.integral_same, sub_zero]
      have hE_eq_Ftot : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L,
          E φ = F.F_tot φ + ∫ s in φ..S.Φ_L, F.Q_tilde s := by
        intro φ hφ
        have hQ1 : IntervalIntegrable F.Q_tilde volume S.Φ₀ φ := by
          refine hQ_ii'.mono_set ?_
          rw [Set.uIcc_of_le hφ.1, Set.uIcc_of_le S.hΦ.le]
          exact Set.Icc_subset_Icc le_rfl hφ.2
        have hQ2 : IntervalIntegrable F.Q_tilde volume φ S.Φ_L := by
          refine hQ_ii'.mono_set ?_
          rw [Set.uIcc_of_le hφ.2, Set.uIcc_of_le S.hΦ.le]
          exact Set.Icc_subset_Icc hφ.1 le_rfl
        have hQ_split : (∫ s in S.Φ₀..φ, F.Q_tilde s) + (∫ s in φ..S.Φ_L, F.Q_tilde s) =
            F.P_XUV := by
          rw [intervalIntegral.integral_add_adjacent_intervals hQ1 hQ2, ← hPXUV_eq]
        have h_eflux := (lemma_2_energy_flux S F hφ).2
        have hEin_def : F.E_in = F.F_tot S.Φ₀ + F.P_XUV := rfl
        dsimp only [E]
        linarith
      have hE_ge_Ftot : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L, F.F_tot φ ≤ E φ := by
        intro φ hφ
        have h_eq := hE_eq_Ftot φ hφ
        have h_rem_nn : 0 ≤ ∫ s in φ..S.Φ_L, F.Q_tilde s :=
          intervalIntegral.integral_nonneg_of_forall hφ.2 (fun _ => hQ_nn _)
        linarith
      have hE_diff : ∀ {φ₁ φ₂ : ℝ}, S.Φ₀ ≤ φ₁ → φ₁ ≤ φ₂ → φ₂ ≤ S.Φ_L →
          E φ₁ - E φ₂ = F.Mdot * (φ₂ - φ₁) + ∫ s in φ₁..φ₂, F.C_tilde s := by
        intro φ₁ φ₂ h1 h12 h2
        have hC1 : IntervalIntegrable F.C_tilde volume S.Φ₀ φ₁ := by
          refine hC_ii'.mono_set ?_
          rw [Set.uIcc_of_le h1, Set.uIcc_of_le S.hΦ.le]
          exact Set.Icc_subset_Icc le_rfl (h12.trans h2)
        have hC12 : IntervalIntegrable F.C_tilde volume φ₁ φ₂ := by
          refine hC_ii'.mono_set ?_
          rw [Set.uIcc_of_le h12, Set.uIcc_of_le S.hΦ.le]
          exact Set.Icc_subset_Icc h1 h2
        have hC_split : (∫ s in S.Φ₀..φ₁, F.C_tilde s) + (∫ s in φ₁..φ₂, F.C_tilde s) =
            ∫ s in S.Φ₀..φ₂, F.C_tilde s :=
          intervalIntegral.integral_add_adjacent_intervals hC1 hC12
        dsimp only [E]
        linarith
      have hE_ΦL_nn : 0 ≤ E S.Φ_L :=
        le_trans hH13 (hE_ge_Ftot S.Φ_L ⟨S.hΦ.le, le_rfl⟩)
      have hE_lower : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L, F.Mdot * (S.Φ_L - φ) ≤ E φ := by
        intro φ hφ
        have hdiff := hE_diff hφ.1 hφ.2 le_rfl
        have hint_nn : 0 ≤ ∫ s in φ..S.Φ_L, F.C_tilde s :=
          intervalIntegral.integral_nonneg_of_forall hφ.2 (fun _ => hC_nn _)
        linarith
      have hE_nonneg : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L, 0 ≤ E φ := by
        intro φ hφ
        have h1 := hE_lower φ hφ
        have h2 : 0 ≤ F.Mdot * (S.Φ_L - φ) :=
          mul_nonneg hM_pos.le (sub_nonneg.mpr hφ.2)
        linarith
      have hE_pos : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L, φ < S.Φ_L → 0 < E φ := by
        intro φ hφ hlt
        have h1 := hE_lower φ hφ
        have h2 : 0 < F.Mdot * (S.Φ_L - φ) :=
          mul_pos hM_pos (sub_pos.mpr hlt)
        linarith
      have hE_cont : ContinuousOn E (Set.Icc S.Φ₀ S.Φ_L) := by
        have h_prim : ContinuousOn (fun φ => ∫ s in S.Φ₀..φ, F.C_tilde s)
            (Set.Icc S.Φ₀ S.Φ_L) := by
          have hp := intervalIntegral.continuousOn_primitive_interval' hC_ii' Set.left_mem_uIcc
          rwa [Set.uIcc_of_le S.hΦ.le] at hp
        have h_lin : ContinuousOn (fun φ => F.E_in - F.Mdot * (φ - S.Φ₀))
            (Set.Icc S.Φ₀ S.Φ_L) :=
          continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
        exact h_lin.sub h_prim
      let b : ℝ := Λ₀ * F.Mdot ^ 3 / (2 * S.G_max)
      have hb_pos : 0 < b := by
        dsimp only [b]
        positivity
      have hC_ge : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)), b / E φ ≤ F.C_tilde φ := by
        have hφ_ioo : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)),
            φ ∈ Set.Ioo S.Φ₀ S.Φ_L := ae_restrict_mem measurableSet_Ioo
        filter_upwards [hφ_ioo, S.ae_regular, ae_mem_dom_on_surf S, hH11, hH12, hC_surf_ae]
          with φ hφ_mem hreg hdom hun hnonadv hC_surf_int
        have hφ_icc : φ ∈ Set.Icc S.Φ₀ S.Φ_L := ⟨hφ_mem.1.le, hφ_mem.2.le⟩
        let μ_φ : Measure Point3 := (S.σ φ).restrict (S.surf φ)
        have hJm_int0 : Integrable (fun x => F.ρ x * F.u_n x) μ_φ := by
          have h1 : Integrable
              (fun x => inner ℝ (F.ρ x • F.u x) (outwardNormal S.Φ_eff x)) μ_φ :=
            F.hJm_trace φ hφ_icc
          have h_eq : (fun x => inner ℝ (F.ρ x • F.u x) (outwardNormal S.Φ_eff x)) =
              (fun x => F.ρ x * F.u_n x) := by
            ext x
            exact real_inner_smul_left (F.u x) (outwardNormal S.Φ_eff x) (F.ρ x)
          rwa [h_eq] at h1
        let c_Λ : ℝ := Λ₀ ^ ((1 : ℝ) / 3)
        have hcΛ_pos : 0 < c_Λ := Real.rpow_pos_of_pos hΛ₀ _
        have hcΛ_cube : c_Λ ^ 3 = Λ₀ := cbrt_rpow_three hΛ₀.le
        have hm_int : Integrable (fun x => c_Λ * (F.ρ x * F.u_n x)) μ_φ :=
          hJm_int0.const_mul c_Λ
        have hk_int : Integrable (fun x => F.ρ x * (F.u_n x) ^ 3) μ_φ :=
          F.hKin_trace φ hφ_icc
        have hc_int : Integrable (fun x => F.Λ_cool x / ‖grad3 S.Φ_eff x‖) μ_φ :=
          hC_surf_int
        have hg_int : Integrable (fun x => ‖grad3 S.Φ_eff x‖) μ_φ :=
          S.integrableOn_grad_Φ φ hφ_icc
        have h_pt_ae : ∀ᵐ x ∂μ_φ,
            0 ≤ c_Λ * (F.ρ x * F.u_n x) ∧
            0 ≤ F.ρ x * (F.u_n x) ^ 3 ∧
            0 ≤ F.Λ_cool x / ‖grad3 S.Φ_eff x‖ ∧
            0 ≤ ‖grad3 S.Φ_eff x‖ ∧
            (c_Λ * (F.ρ x * F.u_n x)) ^ 3 ≤
              (F.ρ x * (F.u_n x) ^ 3) * (F.Λ_cool x / ‖grad3 S.Φ_eff x‖) *
                ‖grad3 S.Φ_eff x‖ := by
          filter_upwards [hreg, hdom, hun] with x hx_reg hx_dom hx_un
          have hρ_pos : 0 < F.ρ x := F.hρ_pos x
          have hnorm_pos : 0 < ‖grad3 S.Φ_eff x‖ := norm_pos_iff.mpr hx_reg
          refine ⟨by positivity, by positivity,
            div_nonneg (F.hΛ_nonneg x) (norm_nonneg _), norm_nonneg _, ?_⟩
          have hcool_x : Λ₀ * (F.ρ x) ^ 2 ≤ F.Λ_cool x := hcool x hx_dom
          have hkin_nn : 0 ≤ F.ρ x * (F.u_n x) ^ 3 := by positivity
          calc (c_Λ * (F.ρ x * F.u_n x)) ^ 3
              = c_Λ ^ 3 * ((F.ρ x * (F.u_n x) ^ 3) * (F.ρ x) ^ 2) := by ring
            _ = (F.ρ x * (F.u_n x) ^ 3) * (Λ₀ * (F.ρ x) ^ 2) := by rw [hcΛ_cube]; ring
            _ ≤ (F.ρ x * (F.u_n x) ^ 3) * F.Λ_cool x :=
                mul_le_mul_of_nonneg_left hcool_x hkin_nn
            _ = (F.ρ x * (F.u_n x) ^ 3) * (F.Λ_cool x / ‖grad3 S.Φ_eff x‖) *
                  ‖grad3 S.Φ_eff x‖ := by
                have hgn : ‖grad3 S.Φ_eff x‖ ≠ 0 := hnorm_pos.ne'
                field
        have h_holder :=
          integral_pow_three_le_mul_three hm_int hk_int hc_int hg_int h_pt_ae
        have h_int_m : (∫ x, c_Λ * (F.ρ x * F.u_n x) ∂μ_φ) = c_Λ * F.Mdot := by
          rw [integral_const_mul]
          have hM_eq : (∫ x, F.ρ x * F.u_n x ∂μ_φ) = F.MdotAt φ := rfl
          rw [hM_eq, (lemma_2_energy_flux S F hφ_icc).1]
        have h_lhs_cube : (∫ x, c_Λ * (F.ρ x * F.u_n x) ∂μ_φ) ^ 3 = Λ₀ * F.Mdot ^ 3 := by
          rw [h_int_m, mul_pow, hcΛ_cube]
        rw [h_lhs_cube] at h_holder
        have h_kin_le : (∫ x, F.ρ x * (F.u_n x) ^ 3 ∂μ_φ) ≤ 2 * E φ :=
          le_trans (kin_flux_le_two_F_tot S F hφ_icc hreg hun hnonadv)
            (mul_le_mul_of_nonneg_left (hE_ge_Ftot φ hφ_icc) (by norm_num))
        have h_G_le : S.G_grav φ ≤ S.G_max :=
          (lemma_1_gauss_law S hφ_icc hreg).2.1
        have h_G_nn : 0 ≤ S.G_grav φ :=
          MeasureTheory.integral_nonneg fun _ => norm_nonneg _
        have hC_φ_nn : 0 ≤ F.C_tilde φ := hC_nn φ
        have hE_φ_pos : 0 < E φ := hE_pos φ hφ_icc hφ_mem.2
        have h_prod_le :
            (∫ x, F.ρ x * (F.u_n x) ^ 3 ∂μ_φ) * F.C_tilde φ * S.G_grav φ ≤
            (2 * E φ) * F.C_tilde φ * S.G_max := by
          have h1 : (∫ x, F.ρ x * (F.u_n x) ^ 3 ∂μ_φ) * F.C_tilde φ ≤
              (2 * E φ) * F.C_tilde φ :=
            mul_le_mul_of_nonneg_right h_kin_le hC_φ_nn
          exact mul_le_mul h1 h_G_le h_G_nn (by positivity)
        have h_bound : Λ₀ * F.Mdot ^ 3 ≤ F.C_tilde φ * E φ * (2 * S.G_max) := by
          have h_c_eq : (∫ x, F.Λ_cool x / ‖grad3 S.Φ_eff x‖ ∂μ_φ) = F.C_tilde φ := rfl
          have h_g_eq : (∫ x, ‖grad3 S.Φ_eff x‖ ∂μ_φ) = S.G_grav φ := rfl
          rw [h_c_eq, h_g_eq] at h_holder
          have h_comm : (2 * E φ) * F.C_tilde φ * S.G_max =
              F.C_tilde φ * E φ * (2 * S.G_max) := by ring
          linarith
        rw [div_le_iff₀ hE_φ_pos]
        dsimp only [b]
        rw [div_le_iff₀ (by positivity)]
        exact h_bound
      have h_ode := ode_separation_bound S.hΦ hM_pos hb_pos hE_cont hE_nonneg hE_pos
        hC_ii' hC_nn hE_diff hC_ge
      rw [hE_Φ₀] at h_ode
      have h_diff_odeH :
          odeH F.Mdot b F.E_in - odeH F.Mdot b 0 =
            F.E_in / F.Mdot - (b / F.Mdot ^ 2) * Real.log (1 + F.Mdot * F.E_in / b) := by
        unfold odeH
        have h_arg_pos : 0 < F.Mdot * F.E_in + b := by positivity
        have h_div_eq : (F.Mdot * F.E_in + b) / b = 1 + F.Mdot * F.E_in / b := by
          have hb0 : b ≠ 0 := hb_pos.ne'
          field
        have h_log_sub : Real.log (F.Mdot * F.E_in + b) - Real.log b =
            Real.log (1 + F.Mdot * F.E_in / b) := by
          rw [← Real.log_div h_arg_pos.ne' hb_pos.ne', h_div_eq]
        have h_z : F.Mdot * 0 + b = b := by ring
        rw [h_z]
        calc F.E_in / F.Mdot - b / F.Mdot ^ 2 * Real.log (F.Mdot * F.E_in + b) -
              (0 / F.Mdot - b / F.Mdot ^ 2 * Real.log b)
            = F.E_in / F.Mdot - (b / F.Mdot ^ 2) *
                (Real.log (F.Mdot * F.E_in + b) - Real.log b) := by ring
          _ = F.E_in / F.Mdot - (b / F.Mdot ^ 2) * Real.log (1 + F.Mdot * F.E_in / b) := by
              rw [h_log_sub]
      rw [h_diff_odeH] at h_ode
      have hdPhi_def : S.Φ_L - S.Φ₀ = S.dPhi := rfl
      rw [hdPhi_def] at h_ode
      let z : ℝ := F.gamma3D Λ₀ * F.dimY ^ 2
      have hdimY_pos : 0 < F.dimY := by
        unfold SteadyFlow.dimY
        positivity
      have hz_pos : 0 < z := by
        dsimp only [z]
        positivity
      have hz_eq : b / (F.Mdot * F.E_in) = z := by
        dsimp only [b, z]
        unfold SteadyFlow.gamma3D SteadyFlow.dimY
        have hG0 : S.G_max ≠ 0 := hGmax_pos.ne'
        have hd0 : S.dPhi ≠ 0 := hdPhi.ne'
        have hE0 : F.E_in ≠ 0 := hEin.ne'
        have hM0' : F.Mdot ≠ 0 := hM_pos.ne'
        field
      have hb_z : b = z * (F.Mdot * F.E_in) :=
        (div_eq_iff (by positivity)).mp hz_eq
      have hz_inv : F.Mdot * F.E_in / b = 1 / z := by
        rw [hb_z]
        have hz0 : z ≠ 0 := hz_pos.ne'
        have hM0' : F.Mdot ≠ 0 := hM_pos.ne'
        have hE0 : F.E_in ≠ 0 := hEin.ne'
        field
      have h_mul := mul_le_mul_of_nonneg_left h_ode
        (show 0 ≤ F.Mdot / F.E_in by positivity)
      have h_lhs_eq : (F.Mdot / F.E_in) * S.dPhi = F.dimY := by
        unfold SteadyFlow.dimY
        ring
      have h_rhs_eq :
          (F.Mdot / F.E_in) *
            (F.E_in / F.Mdot - (b / F.Mdot ^ 2) * Real.log (1 + F.Mdot * F.E_in / b)) =
          1 - transcRHS (F.gamma3D Λ₀) F.dimY := by
        have hRHS_z : transcRHS (F.gamma3D Λ₀) F.dimY = z * Real.log (1 + 1 / z) := by
          unfold transcRHS
          have hz0 : F.gamma3D Λ₀ * F.dimY ^ 2 ≠ 0 := hz_pos.ne'
          rw [ite_eq_right hz0]
        rw [hRHS_z, hz_inv]
        have h_coef : (F.Mdot / F.E_in) * (b / F.Mdot ^ 2) = z := by
          rw [hb_z]
          have hM0' : F.Mdot ≠ 0 := hM_pos.ne'
          have hE0 : F.E_in ≠ 0 := hEin.ne'
          field
        have h_one : (F.Mdot / F.E_in) * (F.E_in / F.Mdot) = 1 := by
          have hM0' : F.Mdot ≠ 0 := hM_pos.ne'
          have hE0 : F.E_in ≠ 0 := hEin.ne'
          field
        calc (F.Mdot / F.E_in) *
              (F.E_in / F.Mdot - (b / F.Mdot ^ 2) * Real.log (1 + 1 / z))
            = (F.Mdot / F.E_in) * (F.E_in / F.Mdot) -
                ((F.Mdot / F.E_in) * (b / F.Mdot ^ 2)) * Real.log (1 + 1 / z) := by ring
          _ = 1 - z * Real.log (1 + 1 / z) := by rw [h_one, h_coef]
      rw [h_lhs_eq, h_rhs_eq] at h_mul
      linarith
  obtain ⟨hdimY_lt1, h_root, h_le⟩ := exists_unique_transc_root hΓ_pos hdimY_nn h_transc_ineq
  exact ⟨hdimY_nn, hdimY_lt1, h_transc_ineq, h_root, h_le⟩

/-- **Theorem 1(3) (Exact asymptotic strong-cooling law and planetary-mass cancellation):**
Under Theorem 1 hypotheses and any reference base radius `R₀ > 0`, `y ≤ 1`, `y ≤ (2 Γ_3D)^(-1/3)`,
and `Mdot ≤ (G_max / (Λ₀ ΔΦ))^(1/3) E_in^(2/3) ≤ (4π R₀ / (Λ₀ K_tide))^(1/3) E_in^(2/3)`,
with equality in the second bound when `Ω = 0` (exact cancellation of planetary mass `M_p`). -/
theorem thm_1_part3_strong_cooling_mass_cancellation (S : RocheShell) (F : SteadyFlow S)
    {Λ₀ R₀ : ℝ} (hΛ₀ : 0 < Λ₀) (hR₀ : 0 < R₀)
    (hG_pos : 0 < S.G_grav S.Φ_L)
    (hMdot : 0 ≤ F.Mdot)
    (hEin : 0 < F.E_in)
    (hcool : ∀ x ∈ S.dom, Λ₀ * (F.ρ x) ^ 2 ≤ F.Λ_cool x)
    (hH11 : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)),
      ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)), 0 ≤ F.u_n x)
    (hH12 : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)), 0 ≤ F.F_nonadv φ)
    (hH13 : 0 ≤ F.F_tot S.Φ_L) :
    F.Mdot ≤ F.E_in / S.dPhi ∧
    F.Mdot ≤ (S.G_max / (Λ₀ * S.dPhi)) ^ ((1 : ℝ) / 3) * F.E_in ^ ((2 : ℝ) / 3) ∧
    (S.G_max / (Λ₀ * S.dPhi)) ^ ((1 : ℝ) / 3) * F.E_in ^ ((2 : ℝ) / 3) ≤
      (4 * Real.pi * R₀ / (Λ₀ * S.K_tide R₀)) ^ ((1 : ℝ) / 3) * F.E_in ^ ((2 : ℝ) / 3) ∧
    (S.Ω = 0 →
      (S.G_max / (Λ₀ * S.dPhi)) ^ ((1 : ℝ) / 3) * F.E_in ^ ((2 : ℝ) / 3) =
        (4 * Real.pi * R₀ / (Λ₀ * S.K_tide R₀)) ^ ((1 : ℝ) / 3) * F.E_in ^ ((2 : ℝ) / 3)) := by
  have hdPhi : 0 < S.dPhi := sub_pos.mpr S.hΦ
  have hG_law_L := lemma_1_gauss_law S ⟨S.hΦ.le, le_rfl⟩ S.ae_regular_endpoints.2
  have hGmax_pos : 0 < S.G_max := lt_of_lt_of_le hG_pos hG_law_L.2.1
  have hGmax_le : S.G_max ≤ 4 * Real.pi * S.G * S.M_p := hG_law_L.2.2
  obtain ⟨hy0, hy1, htransc, _⟩ :=
    thm_1_part1_transcendental S F hΛ₀ hG_pos hMdot hEin hcool hH11 hH12 hH13
  let Γ : ℝ := F.gamma3D Λ₀
  have hΓ_pos : 0 < Γ := by
    dsimp only [Γ]
    unfold SteadyFlow.gamma3D
    positivity
  have h_part1 : F.Mdot ≤ F.E_in / S.dPhi := by
    have hy_le1 : F.Mdot * S.dPhi / F.E_in ≤ 1 := hy1.le
    have h1 : F.Mdot * S.dPhi ≤ F.E_in := (div_le_one hEin).mp hy_le1
    exact (le_div_iff₀ hdPhi).mpr h1
  have h_cubic : 2 * Γ * F.dimY ^ 3 ≤ 1 := by
    rcases hy0.eq_or_lt with hy_eq0 | hy_pos
    · rw [← hy_eq0]
      norm_num
    · let z : ℝ := Γ * F.dimY ^ 2
      have hz_pos : 0 < z := by
        dsimp only [z]
        positivity
      have hRHS_eq : transcRHS Γ F.dimY = z * Real.log (1 + 1 / z) := by
        unfold transcRHS
        have hz_ne : Γ * F.dimY ^ 2 ≠ 0 := hz_pos.ne'
        rw [ite_eq_right hz_ne]
      have h_log_ge : 2 * (1 / z) / (1 / z + 2) ≤ Real.log (1 + 1 / z) :=
        Real.le_log_one_add_of_nonneg (by positivity)
      have h_alg1 : 2 * (1 / z) / (1 / z + 2) = 2 / (1 + 2 * z) := by
        have hz0 : z ≠ 0 := hz_pos.ne'
        have hz2 : 1 / z + 2 ≠ 0 := by positivity
        have hz3 : 1 + 2 * z ≠ 0 := by positivity
        rw [div_eq_iff hz2]
        field
      have h_z_log : 2 * z / (1 + 2 * z) ≤ transcRHS Γ F.dimY := by
        rw [hRHS_eq]
        rw [h_alg1] at h_log_ge
        calc 2 * z / (1 + 2 * z)
            = z * (2 / (1 + 2 * z)) := by ring
          _ ≤ z * Real.log (1 + 1 / z) := mul_le_mul_of_nonneg_left h_log_ge hz_pos.le
      have h_ineq : 2 * z / (1 + 2 * z) ≤ 1 - F.dimY := le_trans h_z_log htransc
      have h_mul : 2 * z ≤ (1 - F.dimY) * (1 + 2 * z) :=
        (div_le_iff₀ (by positivity)).mp h_ineq
      have h_zy : 2 * z * F.dimY = 2 * Γ * F.dimY ^ 3 := by
        dsimp only [z]
        ring
      linarith
  have h_Mdot_cube : F.Mdot ^ 3 ≤ (S.G_max / (Λ₀ * S.dPhi)) * F.E_in ^ 2 := by
    have h_id : 2 * Γ * F.dimY ^ 3 =
        (Λ₀ * S.dPhi * F.Mdot ^ 3) / (S.G_max * F.E_in ^ 2) := by
      dsimp only [Γ]
      unfold SteadyFlow.gamma3D SteadyFlow.dimY
      have hG0 : S.G_max ≠ 0 := hGmax_pos.ne'
      have hd0 : S.dPhi ≠ 0 := hdPhi.ne'
      have hE0 : F.E_in ≠ 0 := hEin.ne'
      field
    rw [h_id] at h_cubic
    have h1 : Λ₀ * S.dPhi * F.Mdot ^ 3 ≤ 1 * (S.G_max * F.E_in ^ 2) :=
      (div_le_iff₀ (by positivity)).mp h_cubic
    rw [one_mul] at h1
    have h2 : F.Mdot ^ 3 ≤ (S.G_max * F.E_in ^ 2) / (Λ₀ * S.dPhi) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h3 : (S.G_max * F.E_in ^ 2) / (Λ₀ * S.dPhi) =
        (S.G_max / (Λ₀ * S.dPhi)) * F.E_in ^ 2 := by ring
    rwa [h3] at h2
  have h_part2 : F.Mdot ≤ (S.G_max / (Λ₀ * S.dPhi)) ^ ((1 : ℝ) / 3) * F.E_in ^ ((2 : ℝ) / 3) := by
    have h_exp2 : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (2 : ℝ) / 3 := by norm_num
    calc F.Mdot
        = (F.Mdot ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := (rpow_three_cbrt hMdot).symm
      _ ≤ ((S.G_max / (Λ₀ * S.dPhi)) * F.E_in ^ 2) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) h_Mdot_cube (by norm_num)
      _ = (S.G_max / (Λ₀ * S.dPhi)) ^ ((1 : ℝ) / 3) * (F.E_in ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (S.G_max / (Λ₀ * S.dPhi)) ^ ((1 : ℝ) / 3) * F.E_in ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_natCast F.E_in 2, ← Real.rpow_mul hEin.le, h_exp2]
  have hKt : S.K_tide R₀ = S.dPhi * R₀ / (S.G * S.M_p) := by
    unfold RocheShell.K_tide
    have hG0 : S.G ≠ 0 := S.hG.ne'
    have hMp0 : S.M_p ≠ 0 := S.hMp.ne'
    have hR0 : R₀ ≠ 0 := hR₀.ne'
    rw [div_eq_iff (by positivity)]
    field
  have hKt_pos : 0 < S.K_tide R₀ := by
    rw [hKt]
    have hG_pos' : 0 < S.G := S.hG
    have hMp_pos' : 0 < S.M_p := S.hMp
    positivity
  have h_cancel : (4 * Real.pi * S.G * S.M_p) / (Λ₀ * S.dPhi) =
      4 * Real.pi * R₀ / (Λ₀ * S.K_tide R₀) := by
    rw [eq_div_iff (by positivity), hKt]
    have hG0 : S.G ≠ 0 := S.hG.ne'
    have hMp0 : S.M_p ≠ 0 := S.hMp.ne'
    have hΛ0 : Λ₀ ≠ 0 := hΛ₀.ne'
    have hd0 : S.dPhi ≠ 0 := hdPhi.ne'
    field
  have h_part3 :
      (S.G_max / (Λ₀ * S.dPhi)) ^ ((1 : ℝ) / 3) * F.E_in ^ ((2 : ℝ) / 3) ≤
        (4 * Real.pi * R₀ / (Λ₀ * S.K_tide R₀)) ^ ((1 : ℝ) / 3) * F.E_in ^ ((2 : ℝ) / 3) := by
    have h_base : S.G_max / (Λ₀ * S.dPhi) ≤ 4 * Real.pi * R₀ / (Λ₀ * S.K_tide R₀) := by
      rw [← h_cancel]
      exact div_le_div_of_nonneg_right hGmax_le (by positivity)
    have h_rpow :
        (S.G_max / (Λ₀ * S.dPhi)) ^ ((1 : ℝ) / 3) ≤
          (4 * Real.pi * R₀ / (Λ₀ * S.K_tide R₀)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) h_base (by norm_num)
    exact mul_le_mul_of_nonneg_right h_rpow (by positivity)
  have h_part4 : S.Ω = 0 →
      (S.G_max / (Λ₀ * S.dPhi)) ^ ((1 : ℝ) / 3) * F.E_in ^ ((2 : ℝ) / 3) =
        (4 * Real.pi * R₀ / (Λ₀ * S.K_tide R₀)) ^ ((1 : ℝ) / 3) * F.E_in ^ ((2 : ℝ) / 3) := by
    intro hΩ0
    have hGmax_eq : S.G_max = 4 * Real.pi * S.G * S.M_p := by
      unfold RocheShell.G_max
      rw [hΩ0]
      ring
    rw [hGmax_eq, h_cancel]
  exact ⟨h_part1, h_part2, h_part3, h_part4⟩

end AtmosphericEscape.Proofs

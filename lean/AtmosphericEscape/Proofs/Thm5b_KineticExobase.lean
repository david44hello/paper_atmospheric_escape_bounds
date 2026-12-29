-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AtmosphericEscape.Defs.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Theorem 5(b): Two-Branch Kinetic Exobase Envelope, Approximants, and Pre-Split Bridge
-/

@[expose] public section

namespace AtmosphericEscape.Proofs

open MeasureTheory Filter Topology
open scoped ContDiff

private lemma continuous_inner_const (n_hat : Point3) :
    Continuous (fun v : Point3 => inner ℝ v n_hat) :=
  continuous_id.inner continuous_const

private lemma continuous_norm_sq : Continuous (fun v : Point3 => ‖v‖ ^ 2) :=
  continuous_norm.pow 2

private lemma measurableSet_escapeCone (n_hat : Point3) (v_esc : ℝ) :
    MeasurableSet (escapeCone n_hat v_esc) := by
  have h1 : IsOpen {v : Point3 | 0 < inner ℝ v n_hat} :=
    isOpen_lt continuous_const (continuous_inner_const n_hat)
  have h2 : IsClosed {v : Point3 | v_esc ≤ ‖v‖} :=
    isClosed_le continuous_const continuous_norm
  change MeasurableSet ({v : Point3 | 0 < inner ℝ v n_hat} ∩ {v : Point3 | v_esc ≤ ‖v‖})
  exact h1.measurableSet.inter h2.measurableSet

private lemma inner_smul_unit {n_hat : Point3} (hn_hat : ‖n_hat‖ = 1) (r : ℝ) :
    inner ℝ (r • n_hat) n_hat = r := by
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hn_hat]
  ring

private lemma norm_smul_unit {n_hat : Point3} (hn_hat : ‖n_hat‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    ‖r • n_hat‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr, hn_hat, mul_one]

private lemma mem_escapeCone_smul_unit {n_hat : Point3} (hn_hat : ‖n_hat‖ = 1)
    {r v_esc : ℝ} (hr_pos : 0 < r) (hr_ge : v_esc ≤ r) :
    r • n_hat ∈ escapeCone n_hat v_esc := by
  refine ⟨?_, ?_⟩
  · rw [inner_smul_unit hn_hat]
    exact hr_pos
  · rw [norm_smul_unit hn_hat hr_pos.le]
    exact hr_ge

private lemma zero_notMem_escapeCone (n_hat : Point3) (v_esc : ℝ) :
    (0 : Point3) ∉ escapeCone n_hat v_esc := by
  intro h
  have h1 := h.1
  rw [inner_zero_left] at h1
  linarith

private lemma neg_norm_mul_le_inner (x y : Point3) : -(‖x‖ * ‖y‖) ≤ inner ℝ x y := by
  have h := real_inner_le_norm (-x) y
  rw [inner_neg_left, norm_neg] at h
  linarith

private lemma setIntegral_mono_of_forall
    {α : Type*} [MeasurableSpace α] {s : Set α} {μ : Measure α} {f g : α → ℝ}
    (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∫ x in s, f x ∂μ ≤ ∫ x in s, g x ∂μ := by
  refine setIntegral_mono_ae_restrict hf hg ?_
  exact (ae_restrict_iff₀ (hf.aestronglyMeasurable.nullMeasurableSet_le hg.aestronglyMeasurable)).2
    (Eventually.of_forall hfg)

private noncomputable def wDirac (w : ℝ) (a : Point3) : Measure Point3 :=
  ENNReal.ofReal w • Measure.dirac a

private lemma isFiniteMeasure_wDirac (w : ℝ) (a : Point3) :
    IsFiniteMeasure (wDirac w a) := by
  refine ⟨?_⟩
  rw [wDirac, FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ a), smul_eq_mul, mul_one]
  exact ENNReal.ofReal_lt_top

private lemma wDirac_univ_toReal {w : ℝ} (hw : 0 ≤ w) (a : Point3) :
    (wDirac w a Set.univ).toReal = w := by
  rw [wDirac, FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ a), smul_eq_mul, mul_one,
    ENNReal.toReal_ofReal hw]

private lemma integrable_wDirac (w : ℝ) (a : Point3) (g : Point3 → ℝ) :
    Integrable g (wDirac w a) :=
  (integrable_dirac (a := a) (f := g) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

private lemma integral_wDirac {w : ℝ} (hw : 0 ≤ w) (a : Point3) (g : Point3 → ℝ) :
    (∫ v, g v ∂wDirac w a) = w * g a := by
  rw [wDirac, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hw, smul_eq_mul]

private lemma setIntegral_wDirac_of_mem {w : ℝ} (hw : 0 ≤ w) {a : Point3} {S : Set Point3}
    (ha : a ∈ S) (g : Point3 → ℝ) :
    (∫ v in S, g v ∂wDirac w a) = w * g a := by
  classical
  rw [wDirac, Measure.restrict_smul, integral_smul_measure, setIntegral_dirac, ite_eq_left ha,
    ENNReal.toReal_ofReal hw, smul_eq_mul]

private lemma setIntegral_wDirac_of_notMem (w : ℝ) {a : Point3} {S : Set Point3}
    (ha : a ∉ S) (g : Point3 → ℝ) :
    (∫ v in S, g v ∂wDirac w a) = 0 := by
  classical
  rw [wDirac, Measure.restrict_smul, integral_smul_measure, setIntegral_dirac, ite_eq_right ha,
    smul_eq_mul, mul_zero]

private noncomputable def rawBump (c : Point3) {r : ℝ} (hr : 0 < r) : ContDiffBump c :=
  ⟨r / 2, r, half_pos hr, half_lt_self hr⟩

private noncomputable def unitBump (c : Point3) {r : ℝ} (hr : 0 < r) : Point3 → ℝ :=
  (rawBump c hr).normed volume

private lemma unitBump_contDiff (c : Point3) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (unitBump c hr) :=
  (rawBump c hr).contDiff_normed (μ := volume)

private lemma unitBump_continuous (c : Point3) {r : ℝ} (hr : 0 < r) :
    Continuous (unitBump c hr) :=
  (rawBump c hr).continuous_normed (μ := volume)

private lemma unitBump_hasCompactSupport (c : Point3) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (unitBump c hr) :=
  (rawBump c hr).hasCompactSupport_normed (μ := volume)

private lemma unitBump_nonneg (c : Point3) {r : ℝ} (hr : 0 < r) (v : Point3) :
    0 ≤ unitBump c hr v :=
  (rawBump c hr).nonneg_normed (μ := volume) v

private lemma unitBump_integrable (c : Point3) {r : ℝ} (hr : 0 < r) :
    Integrable (unitBump c hr) volume :=
  (rawBump c hr).integrable_normed (μ := volume)

private lemma unitBump_integral (c : Point3) {r : ℝ} (hr : 0 < r) :
    (∫ v : Point3, unitBump c hr v) = 1 :=
  (rawBump c hr).integral_normed (μ := volume)

private lemma unitBump_support (c : Point3) {r : ℝ} (hr : 0 < r) :
    Function.support (unitBump c hr) = Metric.ball c r :=
  (rawBump c hr).support_normed_eq (μ := volume)

private lemma unitBump_eq_zero_of_notMem_ball (c : Point3) {r : ℝ} (hr : 0 < r) {v : Point3}
    (hv : v ∉ Metric.ball c r) : unitBump c hr v = 0 := by
  by_contra hne
  exact hv ((unitBump_support c hr) ▸ hne)

private lemma unitBump_mul_integrable (c : Point3) {r : ℝ} (hr : 0 < r)
    {g : Point3 → ℝ} (hg : Continuous g) :
    Integrable (fun v : Point3 => g v * unitBump c hr v) volume :=
  (hg.mul (unitBump_continuous c hr)).integrable_of_hasCompactSupport
    ((unitBump_hasCompactSupport c hr).mul_left (f := g))

private lemma unitBump_integral_ge (c : Point3) {r A : ℝ} (hr : 0 < r)
    {g : Point3 → ℝ} (hg : Continuous g) (hA : ∀ v ∈ Metric.ball c r, A ≤ g v) :
    A ≤ ∫ v : Point3, g v * unitBump c hr v := by
  have h_pt : ∀ v : Point3, A * unitBump c hr v ≤ g v * unitBump c hr v := by
    intro v
    by_cases hv : v ∈ Metric.ball c r
    · exact mul_le_mul_of_nonneg_right (hA v hv) (unitBump_nonneg c hr v)
    · rw [unitBump_eq_zero_of_notMem_ball c hr hv, mul_zero, mul_zero]
  calc
    A = A * ∫ v : Point3, unitBump c hr v := by rw [unitBump_integral c hr, mul_one]
    _ = ∫ v : Point3, A * unitBump c hr v := (integral_const_mul A _).symm
    _ ≤ ∫ v : Point3, g v * unitBump c hr v :=
        integral_mono ((unitBump_integrable c hr).const_mul A)
          (unitBump_mul_integrable c hr hg) h_pt

private lemma unitBump_integral_le (c : Point3) {r B : ℝ} (hr : 0 < r)
    {g : Point3 → ℝ} (hg : Continuous g) (hB : ∀ v ∈ Metric.ball c r, g v ≤ B) :
    (∫ v : Point3, g v * unitBump c hr v) ≤ B := by
  have h_pt : ∀ v : Point3, g v * unitBump c hr v ≤ B * unitBump c hr v := by
    intro v
    by_cases hv : v ∈ Metric.ball c r
    · exact mul_le_mul_of_nonneg_right (hB v hv) (unitBump_nonneg c hr v)
    · rw [unitBump_eq_zero_of_notMem_ball c hr hv, mul_zero, mul_zero]
  calc
    (∫ v : Point3, g v * unitBump c hr v)
        ≤ ∫ v : Point3, B * unitBump c hr v :=
        integral_mono (unitBump_mul_integrable c hr hg)
          ((unitBump_integrable c hr).const_mul B) h_pt
    _ = B * ∫ v : Point3, unitBump c hr v := integral_const_mul B _
    _ = B := by rw [unitBump_integral c hr, mul_one]

private lemma ball_smul_unit_bounds {n_hat : Point3} (hn_hat : ‖n_hat‖ = 1)
    {a r : ℝ} (ha : 0 ≤ a) {v : Point3} (hv : v ∈ Metric.ball (a • n_hat) r) :
    a - r < ‖v‖ ∧ ‖v‖ < a + r ∧ a - r < inner ℝ v n_hat := by
  have hdist : ‖v - a • n_hat‖ < r := by
    rwa [Metric.mem_ball, dist_eq_norm] at hv
  have hnorm_a : ‖a • n_hat‖ = a := norm_smul_unit hn_hat ha
  have h_lower : a - r < ‖v‖ := by
    have h1 : ‖a • n_hat‖ ≤ ‖v‖ + ‖v - a • n_hat‖ := by
      calc
        ‖a • n_hat‖ = ‖v - (v - a • n_hat)‖ :=
          congrArg (fun x : Point3 => ‖x‖) (sub_sub_cancel v (a • n_hat)).symm
        _ ≤ ‖v‖ + ‖v - a • n_hat‖ := norm_sub_le v (v - a • n_hat)
    linarith [h1, hnorm_a, hdist]
  have h_upper : ‖v‖ < a + r := by
    have h1 : ‖v‖ ≤ ‖v - a • n_hat‖ + ‖a • n_hat‖ := by
      calc
        ‖v‖ = ‖(v - a • n_hat) + a • n_hat‖ :=
          congrArg (fun x : Point3 => ‖x‖) (sub_add_cancel v (a • n_hat)).symm
        _ ≤ ‖v - a • n_hat‖ + ‖a • n_hat‖ := norm_add_le (v - a • n_hat) (a • n_hat)
    linarith [h1, hnorm_a, hdist]
  have h_inner : a - r < inner ℝ v n_hat := by
    have hadd : (v - a • n_hat) + a • n_hat = v := sub_add_cancel v (a • n_hat)
    have h1 : inner ℝ v n_hat = inner ℝ (v - a • n_hat) n_hat + a := by
      conv_lhs => rw [← hadd]
      rw [inner_add_left, inner_smul_unit hn_hat]
    have h2 : -(‖v - a • n_hat‖ * ‖n_hat‖) ≤ inner ℝ (v - a • n_hat) n_hat :=
      neg_norm_mul_le_inner (v - a • n_hat) n_hat
    rw [hn_hat, mul_one] at h2
    linarith [h1, h2, hdist]
  exact ⟨h_lower, h_upper, h_inner⟩

/-- **Theorem 5(b) [1/4] (Two-branch kinetic exobase velocity-moment envelope for finite measures):**
For any finite non-negative velocity measure `μ` on `ℝ³` with unit normal `‖n̂‖ = 1`, `m, k_B, v_esc > 0`,
number density `n = μ(ℝ³) ∈ (0, ∞)`, and finite uncentered kinetic temperature `T_kin ≥ 0` defined by
`(3/2) n k_B T_kin = ∫ ½ m ‖v‖² dμ`, proves
`j_esc ≤ n min(√(3 k_B T_kin / m), 3 k_B T_kin / (m v_esc))`, and for `T_kin > 0` the equivalent
dimensionless form `n v_th min(√(3/2), 3 / (2 √λ_J))`. -/
theorem thm_5b_part1_kinetic_envelope
    (μ : Measure Point3) [IsFiniteMeasure μ]
    {n_hat : Point3} {m k_B T_kin v_esc : ℝ}
    (hn_hat : ‖n_hat‖ = 1)
    (hm : 0 < m) (hkB : 0 < k_B) (hT : 0 ≤ T_kin) (hv : 0 < v_esc)
    (hn_pos : 0 < (μ Set.univ).toReal)
    (hMom2_int : Integrable (fun v : Point3 => ‖v‖ ^ 2) μ)
    (hT_def : (3 / 2 : ℝ) * (μ Set.univ).toReal * k_B * T_kin =
      ∫ v : Point3, (1 / 2 : ℝ) * m * ‖v‖ ^ 2 ∂μ) :
    let n := (μ Set.univ).toReal
    jEsc μ n_hat v_esc ≤
      n * min (Real.sqrt (3 * k_B * T_kin / m)) (3 * k_B * T_kin / (m * v_esc)) ∧
    (0 < T_kin →
      let v_th := Real.sqrt (2 * k_B * T_kin / m)
      let lamJ := v_esc ^ 2 / v_th ^ 2
      n * min (Real.sqrt (3 * k_B * T_kin / m)) (3 * k_B * T_kin / (m * v_esc)) =
        n * v_th * min (Real.sqrt (3 / 2 : ℝ)) (3 / (2 * Real.sqrt lamJ))) := by
  dsimp only
  set n := (μ Set.univ).toReal with hn_def
  have hMom2_val : (∫ v : Point3, ‖v‖ ^ 2 ∂μ) = n * (3 * k_B * T_kin / m) := by
    have h1 : (3 / 2 : ℝ) * n * k_B * T_kin =
        (1 / 2 : ℝ) * (m * ∫ v : Point3, ‖v‖ ^ 2 ∂μ) := by
      rw [← mul_assoc, ← integral_const_mul]
      exact hT_def
    have h2 : (∫ v : Point3, ‖v‖ ^ 2 ∂μ) * m = n * (3 * k_B * T_kin) := by
      calc
        (∫ v : Point3, ‖v‖ ^ 2 ∂μ) * m = m * ∫ v : Point3, ‖v‖ ^ 2 ∂μ := mul_comm _ _
        _ = 2 * ((3 / 2 : ℝ) * n * k_B * T_kin) := by linarith [h1]
        _ = n * (3 * k_B * T_kin) := by ring
    have hm_ne : m ≠ 0 := hm.ne'
    apply mul_right_cancel₀ hm_ne
    rw [h2]
    field
  have hMom1_int : Integrable (fun v : Point3 => ‖v‖) μ := by
    refine ((integrable_const (1 : ℝ)).add hMom2_int).mono'
      continuous_norm.aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg v)]
    change ‖v‖ ≤ 1 + ‖v‖ ^ 2
    nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]
  have h_inner_int : Integrable (fun v : Point3 => inner ℝ v n_hat) μ := by
    refine (hMom1_int.mul_const ‖n_hat‖).mono'
      (continuous_inner_const n_hat).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm v n_hat
  have h_branch2 : jEsc μ n_hat v_esc ≤ n * (3 * k_B * T_kin / (m * v_esc)) := by
    calc
      jEsc μ n_hat v_esc
          = ∫ v in escapeCone n_hat v_esc, inner ℝ v n_hat ∂μ := rfl
      _ ≤ ∫ v in escapeCone n_hat v_esc, ‖v‖ ^ 2 / v_esc ∂μ := by
          refine setIntegral_mono_on h_inner_int.integrableOn
            (hMom2_int.div_const v_esc).integrableOn
            (measurableSet_escapeCone n_hat v_esc) fun v hmem => ?_
          have h1 : inner ℝ v n_hat ≤ ‖v‖ := by
            have hcs := real_inner_le_norm v n_hat
            rw [hn_hat, mul_one] at hcs
            exact hcs
          have h2 : ‖v‖ ≤ ‖v‖ ^ 2 / v_esc := by
            rw [le_div_iff₀ hv]
            nlinarith [norm_nonneg v, hmem.2]
          exact h1.trans h2
      _ ≤ ∫ v : Point3, ‖v‖ ^ 2 / v_esc ∂μ :=
          setIntegral_le_integral (hMom2_int.div_const v_esc)
            (Eventually.of_forall fun v => div_nonneg (sq_nonneg ‖v‖) hv.le)
      _ = (∫ v : Point3, ‖v‖ ^ 2 ∂μ) / v_esc := integral_div v_esc _
      _ = n * (3 * k_B * T_kin / (m * v_esc)) := by
          rw [hMom2_val]
          have := hm.ne'
          have := hv.ne'
          field
  have h_branch1 : jEsc μ n_hat v_esc ≤ n * Real.sqrt (3 * k_B * T_kin / m) := by
    let I1 := ∫ v : Point3, ‖v‖ ∂μ
    let I2 := ∫ v : Point3, ‖v‖ ^ 2 ∂μ
    have hj_le_I1 : jEsc μ n_hat v_esc ≤ I1 := by
      calc
        jEsc μ n_hat v_esc
            = ∫ v in escapeCone n_hat v_esc, inner ℝ v n_hat ∂μ := rfl
        _ ≤ ∫ v in escapeCone n_hat v_esc, ‖v‖ ∂μ := by
            refine setIntegral_mono_on h_inner_int.integrableOn hMom1_int.integrableOn
              (measurableSet_escapeCone n_hat v_esc) fun v _ => ?_
            have hcs := real_inner_le_norm v n_hat
            rw [hn_hat, mul_one] at hcs
            exact hcs
        _ ≤ I1 :=
            setIntegral_le_integral hMom1_int (Eventually.of_forall fun v => norm_nonneg v)
    let t := I1 / n
    let g : Point3 → ℝ := fun v => (‖v‖ ^ 2 - (2 * t) * ‖v‖) + t ^ 2
    have hg_nonneg : ∀ v : Point3, 0 ≤ g v := fun v => by
      dsimp [g]
      nlinarith [sq_nonneg (‖v‖ - t)]
    have hg_int_eq : (∫ v : Point3, g v ∂μ) = I2 - (2 * t) * I1 + n * t ^ 2 := by
      dsimp [g]
      rw [integral_add (hMom2_int.sub' (hMom1_int.const_mul (2 * t))) (integrable_const (t ^ 2)),
        integral_sub hMom2_int (hMom1_int.const_mul (2 * t)),
        integral_const_mul, integral_const, measureReal_def, ← hn_def, smul_eq_mul]
    have h_quad_nonneg : 0 ≤ I2 - (2 * t) * I1 + n * t ^ 2 := by
      rw [← hg_int_eq]
      exact integral_nonneg hg_nonneg
    have h_cs : I1 ^ 2 ≤ n * I2 := by
      have hnt : n * t = I1 := mul_div_cancel₀ I1 hn_pos.ne'
      have h_prod : 0 ≤ n * (I2 - (2 * t) * I1 + n * t ^ 2) :=
        mul_nonneg hn_pos.le h_quad_nonneg
      have h_id : n * (I2 - (2 * t) * I1 + n * t ^ 2) = n * I2 - I1 ^ 2 := by
        calc
          n * (I2 - (2 * t) * I1 + n * t ^ 2)
              = n * I2 - 2 * (n * t) * I1 + (n * t) ^ 2 := by ring
          _ = n * I2 - 2 * I1 * I1 + I1 ^ 2 := by rw [hnt]
          _ = n * I2 - I1 ^ 2 := by ring
      linarith [h_prod, h_id]
    let B := n * Real.sqrt (3 * k_B * T_kin / m)
    have hB_nonneg : 0 ≤ B := by
      dsimp [B]
      positivity
    have hI1_sq_le : I1 ^ 2 ≤ B ^ 2 := by
      have hB_sq : B ^ 2 = n * I2 := by
        dsimp [B, I2]
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 3 * k_B * T_kin / m), hMom2_val]
        ring
      linarith [h_cs, hB_sq]
    have hI1_le_B : I1 ≤ B := by
      by_contra hlt
      have hlt' : B < I1 := not_le.1 hlt
      nlinarith [hB_nonneg, hI1_sq_le, hlt']
    exact hj_le_I1.trans hI1_le_B
  refine ⟨?_, ?_⟩
  · rcases le_total (Real.sqrt (3 * k_B * T_kin / m)) (3 * k_B * T_kin / (m * v_esc)) with
      hle | hle
    · rw [min_eq_left hle]
      exact h_branch1
    · rw [min_eq_right hle]
      exact h_branch2
  · intro hT_pos
    set v_th := Real.sqrt (2 * k_B * T_kin / m)
    set lamJ := v_esc ^ 2 / v_th ^ 2
    have hv_th_pos : 0 < v_th := Real.sqrt_pos.2 (by positivity : 0 < 2 * k_B * T_kin / m)
    have hv_th_sq : v_th ^ 2 = 2 * k_B * T_kin / m :=
      Real.sq_sqrt (by positivity : 0 ≤ 2 * k_B * T_kin / m)
    have h_b1 : Real.sqrt (3 * k_B * T_kin / m) = v_th * Real.sqrt (3 / 2 : ℝ) := by
      have hid : 3 * k_B * T_kin / m = (2 * k_B * T_kin / m) * (3 / 2 : ℝ) := by ring
      rw [hid, Real.sqrt_mul (by positivity : 0 ≤ 2 * k_B * T_kin / m)]
    have h_sqrt_lamJ : Real.sqrt lamJ = v_esc / v_th := by
      change Real.sqrt (v_esc ^ 2 / v_th ^ 2) = v_esc / v_th
      rw [← div_pow, Real.sqrt_sq (div_nonneg hv.le hv_th_pos.le)]
    have h_b2 : 3 * k_B * T_kin / (m * v_esc) = v_th * (3 / (2 * Real.sqrt lamJ)) := by
      rw [h_sqrt_lamJ]
      have hvth_ne : v_th ≠ 0 := hv_th_pos.ne'
      have hvesc_ne : v_esc ≠ 0 := hv.ne'
      have hm_ne : m ≠ 0 := hm.ne'
      have hden_ne : 2 * (v_esc / v_th) ≠ 0 := by positivity
      calc
        3 * k_B * T_kin / (m * v_esc)
            = (3 / 2 : ℝ) * (2 * k_B * T_kin / m) / v_esc := by field
        _ = (3 / 2 : ℝ) * v_th ^ 2 / v_esc := by rw [hv_th_sq]
        _ = v_th * (3 / (2 * (v_esc / v_th))) := by field
    rw [h_b1, h_b2]
    rcases le_total (Real.sqrt (3 / 2 : ℝ)) (3 / (2 * Real.sqrt lamJ)) with hle | hle
    · have hle' : v_th * Real.sqrt (3 / 2 : ℝ) ≤ v_th * (3 / (2 * Real.sqrt lamJ)) :=
        mul_le_mul_of_nonneg_left hle hv_th_pos.le
      rw [min_eq_left hle, min_eq_left hle', mul_assoc]
    · have hle' : v_th * (3 / (2 * Real.sqrt lamJ)) ≤ v_th * Real.sqrt (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hle hv_th_pos.le
      rw [min_eq_right hle, min_eq_right hle', mul_assoc]

/-- **Theorem 5(b) [2/4] (Exact attainment by non-negative Radon velocity measures for all `λ_J > 0`):**
For every `n, m, k_B, T_kin, v_esc > 0` and unit normal `‖n̂‖ = 1`, there exists a finite velocity
measure `μ` matching `(n, T_kin)` identically that attains equality in `thm_5b_part1_kinetic_envelope`
(two-component Dirac beam for `λ_J ≥ 3/2`, monoenergetic rms-speed radial beam for `λ_J < 3/2`). -/
theorem thm_5b_part2_radon_attainment
    {n_hat : Point3} {n m k_B T_kin v_esc : ℝ}
    (hn_hat : ‖n_hat‖ = 1)
    (hn : 0 < n) (hm : 0 < m) (hkB : 0 < k_B) (hT : 0 < T_kin) (hv : 0 < v_esc) :
    ∃ μ : Measure Point3,
      IsFiniteMeasure μ ∧
      (μ Set.univ).toReal = n ∧
      Integrable (fun v : Point3 => ‖v‖ ^ 2) μ ∧
      (3 / 2 : ℝ) * n * k_B * T_kin = ∫ v : Point3, (1 / 2 : ℝ) * m * ‖v‖ ^ 2 ∂μ ∧
      jEsc μ n_hat v_esc =
        n * min (Real.sqrt (3 * k_B * T_kin / m)) (3 * k_B * T_kin / (m * v_esc)) := by
  let s := Real.sqrt (3 * k_B * T_kin / m)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity : 0 < 3 * k_B * T_kin / m)
  have hs_sq : s ^ 2 = 3 * k_B * T_kin / m :=
    Real.sq_sqrt (by positivity : 0 ≤ 3 * k_B * T_kin / m)
  have hb2_eq : 3 * k_B * T_kin / (m * v_esc) = s ^ 2 / v_esc := by
    rw [hs_sq, div_div]
  rcases le_or_gt v_esc s with hv_le_s | hs_lt_v
  · refine ⟨wDirac n (s • n_hat),
      isFiniteMeasure_wDirac n (s • n_hat),
      wDirac_univ_toReal hn.le (s • n_hat),
      integrable_wDirac n (s • n_hat) _, ?_, ?_⟩
    · rw [integral_wDirac hn.le, norm_smul_unit hn_hat hs_pos.le, hs_sq]
      have := hm.ne'
      field
    · change (∫ v in escapeCone n_hat v_esc, inner ℝ v n_hat ∂wDirac n (s • n_hat)) =
        n * min s (3 * k_B * T_kin / (m * v_esc))
      rw [setIntegral_wDirac_of_mem hn.le (mem_escapeCone_smul_unit hn_hat hs_pos hv_le_s),
        inner_smul_unit hn_hat, hb2_eq,
        min_eq_left (by rw [le_div_iff₀ hv]; nlinarith [hs_pos, hv_le_s])]
  · let α := s ^ 2 / v_esc ^ 2
    have hα_pos : 0 < α := by
      dsimp [α]
      positivity
    have hα_lt_one : α < 1 := by
      dsimp [α]
      rw [div_lt_one (pow_pos hv 2)]
      nlinarith [hs_pos, hs_lt_v]
    let w₀ := n * (1 - α)
    let w₁ := n * α
    have hw₀ : 0 ≤ w₀ := mul_nonneg hn.le (by linarith [hα_lt_one])
    have hw₁ : 0 ≤ w₁ := mul_nonneg hn.le hα_pos.le
    let μ := wDirac w₀ 0 + wDirac w₁ (v_esc • n_hat)
    have hfin₀ : IsFiniteMeasure (wDirac w₀ 0) := isFiniteMeasure_wDirac w₀ 0
    have hfin₁ : IsFiniteMeasure (wDirac w₁ (v_esc • n_hat)) :=
      isFiniteMeasure_wDirac w₁ (v_esc • n_hat)
    refine ⟨μ, inferInstance, ?_, ?_, ?_, ?_⟩
    · dsimp [μ]
      rw [FunLike.coe_add, Pi.add_apply, wDirac, wDirac, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hw₀ hw₁,
        ENNReal.toReal_ofReal (add_nonneg hw₀ hw₁)]
      dsimp [w₀, w₁]
      ring
    · exact (integrable_wDirac w₀ 0 _).add_measure (integrable_wDirac w₁ (v_esc • n_hat) _)
    · dsimp [μ]
      rw [integral_add_measure (integrable_wDirac _ _ _) (integrable_wDirac _ _ _),
        integral_wDirac hw₀, integral_wDirac hw₁, norm_zero, norm_smul_unit hn_hat hv.le]
      dsimp [w₀, w₁, α]
      rw [hs_sq]
      have := hm.ne'
      have := hv.ne'
      field
    · change (∫ v in escapeCone n_hat v_esc, inner ℝ v n_hat ∂μ) =
        n * min s (3 * k_B * T_kin / (m * v_esc))
      dsimp [μ]
      rw [Measure.restrict_add,
        integral_add_measure (integrable_wDirac _ _ _).integrableOn
          (integrable_wDirac _ _ _).integrableOn,
        setIntegral_wDirac_of_notMem w₀ (zero_notMem_escapeCone n_hat v_esc),
        setIntegral_wDirac_of_mem hw₁ (mem_escapeCone_smul_unit hn_hat hv le_rfl),
        inner_smul_unit hn_hat, zero_add, hb2_eq,
        min_eq_right (by rw [div_le_iff₀ hv]; nlinarith [hs_pos, hs_lt_v])]
      dsimp [w₁, α]
      have := hv.ne'
      field

private lemma integral_comp_inv_smul_point3 (g : Point3 → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ v : Point3, g (R⁻¹ • v)) = R ^ 3 * ∫ w : Point3, g w := by
  have hfin : Module.finrank ℝ Point3 = 3 := finrank_euclideanSpace_fin
  rw [Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Point3) g hR, hfin, smul_eq_mul]

private lemma exists_subsonic_delta {n s v_esc ε : ℝ}
    (hn : 0 < n) (hs_pos : 0 < s) (hv : 0 < v_esc) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ δ * v_esc ≤ s / 2 ∧
      10 * δ * n * v_esc ^ 2 ≤ ε * v_esc := by
  let δ := min (1 / 4 : ℝ) (min (s / (2 * v_esc)) (ε / (10 * n * v_esc)))
  refine ⟨δ, ?_, min_le_left _ _, ?_, ?_⟩
  · exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  · have h : δ ≤ s / (2 * v_esc) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ * (2 * v_esc) ≤ s := (le_div_iff₀ (by positivity : 0 < 2 * v_esc)).1 h
    have h3 : δ * (2 * v_esc) = 2 * (δ * v_esc) := by ring
    linarith [h2, h3]
  · have h : δ ≤ ε / (10 * n * v_esc) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : δ * (10 * n * v_esc) ≤ ε :=
      (le_div_iff₀ (by positivity : 0 < 10 * n * v_esc)).1 h
    calc
      10 * δ * n * v_esc ^ 2 = δ * (10 * n * v_esc) * v_esc := by ring
      _ ≤ ε * v_esc := mul_le_mul_of_nonneg_right h2 hv.le

private lemma subsonic_flux_algebra
    {n s v_esc ε δ m₀_sq m₁_sq : ℝ}
    (hn : 0 < n) (hs_pos : 0 < s) (hv : 0 < v_esc) (hε : 0 < ε) (hs_le_v : s ≤ v_esc)
    (hδ_pos : 0 < δ) (hδ_le_quarter : δ ≤ 1 / 4) (hδ_vesc_le : δ * v_esc ≤ s / 2)
    (hδ_eps_bound : 10 * δ * n * v_esc ^ 2 ≤ ε * v_esc)
    (hm₀_nonneg : 0 ≤ m₀_sq) (hm₀_le : m₀_sq ≤ (δ * v_esc) ^ 2)
    (hm₁_ge : ((1 + δ) * v_esc) ^ 2 ≤ m₁_sq) (hm₁_le : m₁_sq ≤ ((1 + 3 * δ) * v_esc) ^ 2) :
    ∃ α : ℝ,
      0 < α ∧
      0 ≤ 1 - α ∧
      (1 - α) * m₀_sq + α * m₁_sq = s ^ 2 ∧
      n * (s ^ 2 / v_esc) - ε ≤ n * α * v_esc := by
  have hr_lt : (δ * v_esc) ^ 2 < s ^ 2 := by
    have hpos : 0 ≤ δ * v_esc := mul_nonneg hδ_pos.le hv.le
    nlinarith [hs_pos, hδ_vesc_le, hpos]
  have hm₀_lt_s : m₀_sq < s ^ 2 := hm₀_le.trans_lt hr_lt
  have hs_lt_m₁ : s ^ 2 < m₁_sq := by
    have h1 : s ^ 2 ≤ v_esc ^ 2 := by nlinarith [hs_pos, hs_le_v]
    have h2 : v_esc < (1 + δ) * v_esc := by nlinarith [hδ_pos, hv]
    have h3 : v_esc ^ 2 < ((1 + δ) * v_esc) ^ 2 := by nlinarith [hv, h2]
    exact (h1.trans_lt h3).trans_le hm₁_ge
  have hden_pos : 0 < m₁_sq - m₀_sq := sub_pos.2 (hm₀_lt_s.trans hs_lt_m₁)
  let α := (s ^ 2 - m₀_sq) / (m₁_sq - m₀_sq)
  have hα_pos : 0 < α := div_pos (sub_pos.2 hm₀_lt_s) hden_pos
  have hα_lt_one : α < 1 := (div_lt_one hden_pos).2 (by linarith [hs_lt_m₁])
  refine ⟨α, hα_pos, by linarith [hα_lt_one], ?_, ?_⟩
  · dsimp [α]
    have := hden_pos.ne'
    field
  · let D := (1 + 9 * δ) * v_esc
    have hD_pos : 0 < D := mul_pos (by linarith [hδ_pos]) hv
    suffices h_mul : D * (n * (s ^ 2 / v_esc) - ε) ≤ D * (n * α * v_esc) by
      exact le_of_mul_le_mul_left h_mul hD_pos
    have h_m1_bound : m₁_sq - m₀_sq ≤ (1 + 9 * δ) * v_esc ^ 2 := by
      have hq : (1 + 3 * δ) ^ 2 ≤ 1 + 9 * δ := by nlinarith [hδ_pos, hδ_le_quarter]
      have hq2 : ((1 + 3 * δ) * v_esc) ^ 2 ≤ (1 + 9 * δ) * v_esc ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hq (sq_nonneg v_esc)
      linarith [hm₀_nonneg, hm₁_le, hq2]
    have h_rhs_ge : n * (s ^ 2 - (δ * v_esc) ^ 2) ≤ D * (n * α * v_esc) := by
      have hα_mul : α * (m₁_sq - m₀_sq) = s ^ 2 - m₀_sq :=
        div_mul_cancel₀ _ hden_pos.ne'
      have h1 : s ^ 2 - (δ * v_esc) ^ 2 ≤ α * ((1 + 9 * δ) * v_esc ^ 2) := by
        calc
          s ^ 2 - (δ * v_esc) ^ 2 ≤ s ^ 2 - m₀_sq := by linarith [hm₀_le]
          _ = α * (m₁_sq - m₀_sq) := hα_mul.symm
          _ ≤ α * ((1 + 9 * δ) * v_esc ^ 2) :=
              mul_le_mul_of_nonneg_left h_m1_bound hα_pos.le
      calc
        n * (s ^ 2 - (δ * v_esc) ^ 2)
            ≤ n * (α * ((1 + 9 * δ) * v_esc ^ 2)) := mul_le_mul_of_nonneg_left h1 hn.le
        _ = D * (n * α * v_esc) := by dsimp [D]; ring
    have h_lhs_le : D * (n * (s ^ 2 / v_esc) - ε) ≤ n * (s ^ 2 - (δ * v_esc) ^ 2) := by
      have h_lhs_eq : D * (n * (s ^ 2 / v_esc) - ε) =
          (1 + 9 * δ) * (n * s ^ 2 - ε * v_esc) := by
        dsimp [D]
        have := hv.ne'
        field
      rw [h_lhs_eq]
      have h_diff : n * (s ^ 2 - (δ * v_esc) ^ 2) - (1 + 9 * δ) * (n * s ^ 2 - ε * v_esc) =
          (ε * v_esc - 10 * δ * n * v_esc ^ 2) + 9 * δ * ε * v_esc +
          9 * δ * n * (v_esc ^ 2 - s ^ 2) + n * (δ - δ ^ 2) * v_esc ^ 2 := by
        ring
      have ht1 : 0 ≤ ε * v_esc - 10 * δ * n * v_esc ^ 2 := by linarith [hδ_eps_bound]
      have ht2 : 0 ≤ 9 * δ * ε * v_esc :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ_pos.le) hε.le) hv.le
      have ht3 : 0 ≤ 9 * δ * n * (v_esc ^ 2 - s ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ_pos.le) hn.le)
          (by nlinarith [hs_pos, hs_le_v])
      have ht4 : 0 ≤ n * (δ - δ ^ 2) * v_esc ^ 2 :=
        mul_nonneg (mul_nonneg hn.le (by nlinarith [hδ_pos, hδ_le_quarter])) (sq_nonneg v_esc)
      linarith [h_diff, ht1, ht2, ht3, ht4]
    exact h_lhs_le.trans h_rhs_ge

private lemma smooth_supremum_subsonic
    {n_hat : Point3} {n m k_B T_kin v_esc ε s : ℝ}
    (hn_hat : ‖n_hat‖ = 1)
    (hn : 0 < n) (hm : 0 < m) (hv : 0 < v_esc) (hε : 0 < ε)
    (hs_pos : 0 < s) (hs_sq : s ^ 2 = 3 * k_B * T_kin / m) (hs_le_v : s ≤ v_esc) :
    ∃ f : Point3 → ℝ,
      ContDiff ℝ ∞ f ∧
      HasCompactSupport f ∧
      (∀ v, 0 ≤ f v) ∧
      (∫ v : Point3, f v) = n ∧
      (∫ v : Point3, (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * f v) = (3 / 2 : ℝ) * n * k_B * T_kin ∧
      n * (s ^ 2 / v_esc) - ε ≤
        ∫ v in escapeCone n_hat v_esc, inner ℝ v n_hat * f v := by
  obtain ⟨δ, hδ_pos, hδ_le_quarter, hδ_vesc_le, hδ_eps_bound⟩ :=
    exists_subsonic_delta hn hs_pos hv hε
  have hr_pos : 0 < δ * v_esc := mul_pos hδ_pos hv
  let c₁ : Point3 := ((1 + 2 * δ) * v_esc) • n_hat
  have hm₀_nonneg : 0 ≤ ∫ v : Point3, ‖v‖ ^ 2 * unitBump 0 hr_pos v :=
    unitBump_integral_ge 0 hr_pos continuous_norm_sq (fun v _ => sq_nonneg ‖v‖)
  have hm₀_le : (∫ v : Point3, ‖v‖ ^ 2 * unitBump 0 hr_pos v) ≤ (δ * v_esc) ^ 2 := by
    refine unitBump_integral_le 0 hr_pos continuous_norm_sq (fun v hmem => ?_)
    rw [Metric.mem_ball, dist_zero_right] at hmem
    nlinarith [norm_nonneg v, hmem]
  have hc₁_bounds : ∀ v ∈ Metric.ball c₁ (δ * v_esc),
      (1 + δ) * v_esc < ‖v‖ ∧ ‖v‖ < (1 + 3 * δ) * v_esc ∧
      (1 + δ) * v_esc < inner ℝ v n_hat := by
    intro v hmem
    have h12_nonneg : 0 ≤ (1 + 2 * δ) * v_esc :=
      mul_nonneg (by linarith [hδ_pos]) hv.le
    have hb := ball_smul_unit_bounds hn_hat h12_nonneg hmem
    have hsub : (1 + 2 * δ) * v_esc - δ * v_esc = (1 + δ) * v_esc := by ring
    have hadd : (1 + 2 * δ) * v_esc + δ * v_esc = (1 + 3 * δ) * v_esc := by ring
    rw [hsub] at hb
    rw [hadd] at hb
    exact hb
  have h_ball_sub : Metric.ball c₁ (δ * v_esc) ⊆ escapeCone n_hat v_esc := by
    intro v hmem
    obtain ⟨h_low, _, h_in⟩ := hc₁_bounds v hmem
    have h1d_pos : 0 < (1 + δ) * v_esc := mul_pos (by linarith [hδ_pos]) hv
    have hge : v_esc ≤ (1 + δ) * v_esc := by nlinarith [hδ_pos, hv]
    exact ⟨h1d_pos.trans h_in, hge.trans h_low.le⟩
  have hm₁_ge : ((1 + δ) * v_esc) ^ 2 ≤ ∫ v : Point3, ‖v‖ ^ 2 * unitBump c₁ hr_pos v := by
    refine unitBump_integral_ge c₁ hr_pos continuous_norm_sq (fun v hmem => ?_)
    have h_low := (hc₁_bounds v hmem).1
    have hpos : 0 < (1 + δ) * v_esc := mul_pos (by linarith [hδ_pos]) hv
    nlinarith [hpos, h_low]
  have hm₁_le : (∫ v : Point3, ‖v‖ ^ 2 * unitBump c₁ hr_pos v) ≤ ((1 + 3 * δ) * v_esc) ^ 2 := by
    refine unitBump_integral_le c₁ hr_pos continuous_norm_sq (fun v hmem => ?_)
    have h_up := (hc₁_bounds v hmem).2.1
    nlinarith [norm_nonneg v, h_up]
  have h_vn1_ge : (1 + δ) * v_esc ≤ ∫ v : Point3, inner ℝ v n_hat * unitBump c₁ hr_pos v :=
    unitBump_integral_ge c₁ hr_pos (continuous_inner_const n_hat)
      (fun v hmem => (hc₁_bounds v hmem).2.2.le)
  obtain ⟨α, hα_pos, h1mα_nonneg, h_comb, h_alg_flux⟩ :=
    subsonic_flux_algebra hn hs_pos hv hε hs_le_v
      hδ_pos hδ_le_quarter hδ_vesc_le hδ_eps_bound
      hm₀_nonneg hm₀_le hm₁_ge hm₁_le
  let f : Point3 → ℝ :=
    ((fun _ : Point3 => n * (1 - α)) * unitBump 0 hr_pos) +
      ((fun _ : Point3 => n * α) * unitBump c₁ hr_pos)
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.mul (unitBump_contDiff 0 hr_pos)).add
      (contDiff_const.mul (unitBump_contDiff c₁ hr_pos))
  · exact ((unitBump_hasCompactSupport 0 hr_pos).mul_left (f := fun _ => n * (1 - α))).add
      ((unitBump_hasCompactSupport c₁ hr_pos).mul_left (f := fun _ => n * α))
  · intro v
    dsimp [f]
    exact add_nonneg
      (mul_nonneg (mul_nonneg hn.le h1mα_nonneg) (unitBump_nonneg 0 hr_pos v))
      (mul_nonneg (mul_nonneg hn.le hα_pos.le) (unitBump_nonneg c₁ hr_pos v))
  · dsimp [f]
    rw [integral_add ((unitBump_integrable 0 hr_pos).const_mul _)
          ((unitBump_integrable c₁ hr_pos).const_mul _),
      integral_const_mul, integral_const_mul,
      unitBump_integral 0 hr_pos, unitBump_integral c₁ hr_pos]
    ring
  · have h_eq : (fun v : Point3 => (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * f v) =
        (fun v : Point3 =>
          ((1 / 2 : ℝ) * m * n * (1 - α)) * (‖v‖ ^ 2 * unitBump 0 hr_pos v) +
          ((1 / 2 : ℝ) * m * n * α) * (‖v‖ ^ 2 * unitBump c₁ hr_pos v)) := by
      ext v
      dsimp [f]
      ring
    rw [h_eq,
      integral_add ((unitBump_mul_integrable 0 hr_pos continuous_norm_sq).const_mul _)
        ((unitBump_mul_integrable c₁ hr_pos continuous_norm_sq).const_mul _),
      integral_const_mul, integral_const_mul]
    calc
      ((1 / 2 : ℝ) * m * n * (1 - α)) * (∫ v : Point3, ‖v‖ ^ 2 * unitBump 0 hr_pos v) +
          ((1 / 2 : ℝ) * m * n * α) * (∫ v : Point3, ‖v‖ ^ 2 * unitBump c₁ hr_pos v)
          = (1 / 2 : ℝ) * m * n *
              ((1 - α) * (∫ v : Point3, ‖v‖ ^ 2 * unitBump 0 hr_pos v) +
                α * (∫ v : Point3, ‖v‖ ^ 2 * unitBump c₁ hr_pos v)) := by ring
      _ = (1 / 2 : ℝ) * m * n * s ^ 2 := by rw [h_comb]
      _ = (3 / 2 : ℝ) * n * k_B * T_kin := by
            rw [hs_sq]
            have := hm.ne'
            field
  · have h_int0 : Integrable (fun v : Point3 =>
        (n * (1 - α)) * (inner ℝ v n_hat * unitBump 0 hr_pos v)) volume :=
      (unitBump_mul_integrable 0 hr_pos (continuous_inner_const n_hat)).const_mul _
    have h_int1 : Integrable (fun v : Point3 =>
        (n * α) * (inner ℝ v n_hat * unitBump c₁ hr_pos v)) volume :=
      (unitBump_mul_integrable c₁ hr_pos (continuous_inner_const n_hat)).const_mul _
    have h_intf : Integrable (fun v : Point3 => inner ℝ v n_hat * f v) volume :=
      (h_int0.add h_int1).congr (Eventually.of_forall fun v => by dsimp [f]; ring)
    have h_set_ge :
        (∫ v in escapeCone n_hat v_esc, (n * α) * (inner ℝ v n_hat * unitBump c₁ hr_pos v)) ≤
          ∫ v in escapeCone n_hat v_esc, inner ℝ v n_hat * f v := by
      refine setIntegral_mono_on h_int1.integrableOn h_intf.integrableOn
        (measurableSet_escapeCone n_hat v_esc) fun v hmem => ?_
      have h0 : 0 ≤ (n * (1 - α)) * (inner ℝ v n_hat * unitBump 0 hr_pos v) :=
        mul_nonneg (mul_nonneg hn.le h1mα_nonneg)
          (mul_nonneg hmem.1.le (unitBump_nonneg 0 hr_pos v))
      have hid : inner ℝ v n_hat * f v =
          (n * (1 - α)) * (inner ℝ v n_hat * unitBump 0 hr_pos v) +
          (n * α) * (inner ℝ v n_hat * unitBump c₁ hr_pos v) := by
        dsimp [f]
        ring
      linarith [hid, h0]
    have h_set_eq :
        (∫ v in escapeCone n_hat v_esc, (n * α) * (inner ℝ v n_hat * unitBump c₁ hr_pos v)) =
          (n * α) * ∫ v : Point3, inner ℝ v n_hat * unitBump c₁ hr_pos v := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_const_mul]
      intro v hv_not
      have hv_not_ball : v ∉ Metric.ball c₁ (δ * v_esc) := fun h => hv_not (h_ball_sub h)
      rw [unitBump_eq_zero_of_notMem_ball c₁ hr_pos hv_not_ball, mul_zero, mul_zero]
    have h_vesc_le : v_esc ≤ ∫ v : Point3, inner ℝ v n_hat * unitBump c₁ hr_pos v := by
      have h1 : v_esc ≤ (1 + δ) * v_esc := by nlinarith [hδ_pos, hv]
      exact h1.trans h_vn1_ge
    have h_flux_ge : n * α * v_esc ≤
        ∫ v in escapeCone n_hat v_esc, inner ℝ v n_hat * f v := by
      calc
        n * α * v_esc
            ≤ (n * α) * ∫ v : Point3, inner ℝ v n_hat * unitBump c₁ hr_pos v :=
              mul_le_mul_of_nonneg_left h_vesc_le (mul_nonneg hn.le hα_pos.le)
        _ = ∫ v in escapeCone n_hat v_esc, (n * α) * (inner ℝ v n_hat * unitBump c₁ hr_pos v) :=
              h_set_eq.symm
        _ ≤ ∫ v in escapeCone n_hat v_esc, inner ℝ v n_hat * f v := h_set_ge
    exact h_alg_flux.trans h_flux_ge

private lemma exists_supersonic_delta {n s v_esc ε : ℝ}
    (hn : 0 < n) (hs_pos : 0 < s) (hv_lt_s : v_esc < s) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ 3 * s * δ ≤ s - v_esc ∧ 3 * n * s * δ ≤ ε := by
  have hsub_pos : 0 < s - v_esc := sub_pos.2 hv_lt_s
  let δ := min (1 / 4 : ℝ) (min ((s - v_esc) / (3 * s)) (ε / (3 * n * s)))
  refine ⟨δ, ?_, min_le_left _ _, ?_, ?_⟩
  · exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  · have h : δ ≤ (s - v_esc) / (3 * s) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ * (3 * s) ≤ s - v_esc := (le_div_iff₀ (by positivity : 0 < 3 * s)).1 h
    rwa [mul_comm δ (3 * s)] at h2
  · have h : δ ≤ ε / (3 * n * s) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : δ * (3 * n * s) ≤ ε := (le_div_iff₀ (by positivity : 0 < 3 * n * s)).1 h
    rwa [mul_comm δ (3 * n * s)] at h2

private lemma supersonic_flux_algebra
    {n s v_esc ε δ m_sq : ℝ}
    (hn : 0 < n) (hs_pos : 0 < s) (hv_lt_s : v_esc < s) (hε : 0 < ε)
    (hδ_pos : 0 < δ) (hδ_le_quarter : δ ≤ 1 / 4)
    (hδ_gap_bound : 3 * s * δ ≤ s - v_esc) (hδ_eps_bound : 3 * n * s * δ ≤ ε)
    (hm_sq_ge : ((1 - δ) * s) ^ 2 ≤ m_sq) (hm_sq_le : m_sq ≤ ((1 + δ) * s) ^ 2) :
    ∃ r_scale : ℝ,
      0 < r_scale ∧
      r_scale ^ 2 * m_sq = s ^ 2 ∧
      v_esc ≤ r_scale * ((1 - δ) * s) ∧
      n * s - ε ≤ n * (r_scale * ((1 - δ) * s)) := by
  have h1mδs_pos : 0 < (1 - δ) * s := mul_pos (by linarith [hδ_le_quarter]) hs_pos
  have hm_sq_pos : 0 < m_sq := lt_of_lt_of_le (pow_pos h1mδs_pos 2) hm_sq_ge
  let σ := Real.sqrt m_sq
  have hσ_pos : 0 < σ := Real.sqrt_pos.2 hm_sq_pos
  have hσ_sq : σ ^ 2 = m_sq := Real.sq_sqrt hm_sq_pos.le
  have hσ_le : σ ≤ (1 + δ) * s := by
    have h1pδs_nonneg : 0 ≤ (1 + δ) * s := mul_nonneg (by linarith [hδ_pos]) hs_pos.le
    rw [← Real.sqrt_sq h1pδs_nonneg]
    exact Real.sqrt_le_sqrt hm_sq_le
  let r_scale := s / σ
  have hrs_pos : 0 < r_scale := div_pos hs_pos hσ_pos
  have hrs_sigma : r_scale * σ = s := div_mul_cancel₀ s hσ_pos.ne'
  have hrs_sq : r_scale ^ 2 * m_sq = s ^ 2 := by
    dsimp [r_scale]
    rw [div_pow, hσ_sq, div_mul_cancel₀ _ hm_sq_pos.ne']
  have hX_bound : (1 - δ) * s ≤ (1 + δ) * (r_scale * ((1 - δ) * s)) := by
    have h1 : r_scale * σ ≤ r_scale * ((1 + δ) * s) :=
      mul_le_mul_of_nonneg_left hσ_le hrs_pos.le
    rw [hrs_sigma] at h1
    have h2 : (1 - δ) * s ≤ (1 - δ) * (r_scale * ((1 + δ) * s)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith [hδ_le_quarter])
    have hid : (1 - δ) * (r_scale * ((1 + δ) * s)) =
        (1 + δ) * (r_scale * ((1 - δ) * s)) := by ring
    rwa [hid] at h2
  have hX_ge_vesc : v_esc ≤ r_scale * ((1 - δ) * s) := by
    have h_id : (1 - δ) * s - (1 + δ) * v_esc =
        (s - v_esc - 3 * s * δ) + s * δ + (s * δ - δ * v_esc) := by ring
    have ha : 0 ≤ s - v_esc - 3 * s * δ := sub_nonneg.2 hδ_gap_bound
    have hb : 0 ≤ s * δ := mul_nonneg hs_pos.le hδ_pos.le
    have hc : 0 ≤ s * δ - δ * v_esc := sub_nonneg.2 (by
      rw [mul_comm s δ]
      exact mul_le_mul_of_nonneg_left hv_lt_s.le hδ_pos.le)
    have h1 : (1 + δ) * v_esc ≤ (1 - δ) * s := by linarith [h_id, ha, hb, hc]
    exact le_of_mul_le_mul_left (h1.trans hX_bound) (by linarith [hδ_pos] : 0 < 1 + δ)
  have h_eps_ineq : n * s - ε ≤ n * (r_scale * ((1 - δ) * s)) := by
    suffices h_mul : (1 + δ) * (n * s - ε) ≤ (1 + δ) * (n * (r_scale * ((1 - δ) * s))) by
      exact le_of_mul_le_mul_left h_mul (by linarith [hδ_pos] : 0 < 1 + δ)
    have h_rhs_ge : n * ((1 - δ) * s) ≤ (1 + δ) * (n * (r_scale * ((1 - δ) * s))) := by
      calc
        n * ((1 - δ) * s)
            ≤ n * ((1 + δ) * (r_scale * ((1 - δ) * s))) :=
              mul_le_mul_of_nonneg_left hX_bound hn.le
        _ = (1 + δ) * (n * (r_scale * ((1 - δ) * s))) := by ring
    have h_lhs_le : (1 + δ) * (n * s - ε) ≤ n * ((1 - δ) * s) := by
      have h_diff : n * ((1 - δ) * s) - (1 + δ) * (n * s - ε) =
          (ε - 3 * n * s * δ) + n * s * δ + δ * ε := by ring
      have ht1 : 0 ≤ ε - 3 * n * s * δ := sub_nonneg.2 hδ_eps_bound
      have ht2 : 0 ≤ n * s * δ := mul_nonneg (mul_nonneg hn.le hs_pos.le) hδ_pos.le
      have ht3 : 0 ≤ δ * ε := mul_nonneg hδ_pos.le hε.le
      linarith [h_diff, ht1, ht2, ht3]
    exact h_lhs_le.trans h_rhs_ge
  exact ⟨r_scale, hrs_pos, hrs_sq, hX_ge_vesc, h_eps_ineq⟩

private lemma smooth_supremum_supersonic
    {n_hat : Point3} {n m k_B T_kin v_esc ε s : ℝ}
    (hn_hat : ‖n_hat‖ = 1)
    (hn : 0 < n) (hm : 0 < m) (hv : 0 < v_esc) (hε : 0 < ε)
    (hs_pos : 0 < s) (hs_sq : s ^ 2 = 3 * k_B * T_kin / m) (hv_lt_s : v_esc < s) :
    ∃ f : Point3 → ℝ,
      ContDiff ℝ ∞ f ∧
      HasCompactSupport f ∧
      (∀ v, 0 ≤ f v) ∧
      (∫ v : Point3, f v) = n ∧
      (∫ v : Point3, (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * f v) = (3 / 2 : ℝ) * n * k_B * T_kin ∧
      n * s - ε ≤
        ∫ v in escapeCone n_hat v_esc, inner ℝ v n_hat * f v := by
  obtain ⟨δ, hδ_pos, hδ_le_quarter, hδ_gap_bound, hδ_eps_bound⟩ :=
    exists_supersonic_delta hn hs_pos hv_lt_s hε
  have hr_pos : 0 < δ * s := mul_pos hδ_pos hs_pos
  let c : Point3 := s • n_hat
  have hc_bounds : ∀ w ∈ Metric.ball c (δ * s),
      (1 - δ) * s < ‖w‖ ∧ ‖w‖ < (1 + δ) * s ∧ (1 - δ) * s < inner ℝ w n_hat := by
    intro w hmem
    have hb := ball_smul_unit_bounds hn_hat hs_pos.le hmem
    have hsub : s - δ * s = (1 - δ) * s := by ring
    have hadd : s + δ * s = (1 + δ) * s := by ring
    rw [hsub] at hb
    rw [hadd] at hb
    exact hb
  have h1mδs_pos : 0 < (1 - δ) * s := mul_pos (by linarith [hδ_le_quarter]) hs_pos
  have hm_sq_ge : ((1 - δ) * s) ^ 2 ≤ ∫ w : Point3, ‖w‖ ^ 2 * unitBump c hr_pos w := by
    refine unitBump_integral_ge c hr_pos continuous_norm_sq (fun w hmem => ?_)
    have h_low := (hc_bounds w hmem).1
    nlinarith [h1mδs_pos, h_low]
  have hm_sq_le : (∫ w : Point3, ‖w‖ ^ 2 * unitBump c hr_pos w) ≤ ((1 + δ) * s) ^ 2 := by
    refine unitBump_integral_le c hr_pos continuous_norm_sq (fun w hmem => ?_)
    have h_up := (hc_bounds w hmem).2.1
    nlinarith [norm_nonneg w, h_up]
  have h_wn_ge : (1 - δ) * s ≤ ∫ w : Point3, inner ℝ w n_hat * unitBump c hr_pos w :=
    unitBump_integral_ge c hr_pos (continuous_inner_const n_hat)
      (fun w hmem => (hc_bounds w hmem).2.2.le)
  obtain ⟨r_scale, hrs_pos, hrs_sq, hX_ge_vesc, h_eps_ineq⟩ :=
    supersonic_flux_algebra hn hs_pos hv_lt_s hε hδ_pos hδ_le_quarter
      hδ_gap_bound hδ_eps_bound hm_sq_ge hm_sq_le
  let f : Point3 → ℝ :=
    (fun _ : Point3 => n * (r_scale ^ 3)⁻¹) *
      (fun v : Point3 => unitBump c hr_pos (r_scale⁻¹ • v))
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul
      ((unitBump_contDiff c hr_pos).comp (contDiff_const_smul r_scale⁻¹))
  · exact ((unitBump_hasCompactSupport c hr_pos).comp_smul
      (inv_ne_zero hrs_pos.ne')).mul_left (f := fun _ => n * (r_scale ^ 3)⁻¹)
  · intro v
    dsimp [f]
    exact mul_nonneg (mul_nonneg hn.le (inv_nonneg.2 (pow_nonneg hrs_pos.le 3)))
      (unitBump_nonneg c hr_pos _)
  · change (∫ v : Point3, (n * (r_scale ^ 3)⁻¹) * unitBump c hr_pos (r_scale⁻¹ • v)) = n
    rw [integral_const_mul, integral_comp_inv_smul_point3 (unitBump c hr_pos) hrs_pos.le,
      unitBump_integral c hr_pos, mul_one]
    have := hrs_pos.ne'
    field
  · let G_sq : Point3 → ℝ := fun w => ‖w‖ ^ 2 * unitBump c hr_pos w
    have h_eq : (fun v : Point3 => (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * f v) =
        (fun v : Point3 => ((1 / 2 : ℝ) * m * n * r_scale ^ 2 * (r_scale ^ 3)⁻¹) *
          G_sq (r_scale⁻¹ • v)) := by
      ext v
      have hv_resc : r_scale • (r_scale⁻¹ • v) = v := by
        rw [smul_smul, mul_inv_cancel₀ hrs_pos.ne', one_smul]
      have hnorm_v : ‖v‖ = r_scale * ‖r_scale⁻¹ • v‖ := by
        conv_lhs => rw [← hv_resc]
        rw [norm_smul, Real.norm_of_nonneg hrs_pos.le]
      dsimp [f, G_sq]
      rw [hnorm_v]
      ring
    rw [h_eq, integral_const_mul, integral_comp_inv_smul_point3 G_sq hrs_pos.le]
    dsimp only [G_sq]
    calc
      ((1 / 2 : ℝ) * m * n * r_scale ^ 2 * (r_scale ^ 3)⁻¹) *
          (r_scale ^ 3 * ∫ w : Point3, ‖w‖ ^ 2 * unitBump c hr_pos w)
          = (1 / 2 : ℝ) * m * n *
              (r_scale ^ 2 * ∫ w : Point3, ‖w‖ ^ 2 * unitBump c hr_pos w) := by
            have := hrs_pos.ne'
            field
      _ = (1 / 2 : ℝ) * m * n * s ^ 2 := by rw [hrs_sq]
      _ = (3 / 2 : ℝ) * n * k_B * T_kin := by
            rw [hs_sq]
            have := hm.ne'
            field
  · have h_set_eq : (∫ v in escapeCone n_hat v_esc, inner ℝ v n_hat * f v) =
        ∫ v : Point3, inner ℝ v n_hat * f v := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv_not => ?_)
      have hw_not_ball : r_scale⁻¹ • v ∉ Metric.ball c (δ * s) := by
        intro hw
        obtain ⟨h_low, _, h_in⟩ := hc_bounds (r_scale⁻¹ • v) hw
        have hv_resc : r_scale • (r_scale⁻¹ • v) = v := by
          rw [smul_smul, mul_inv_cancel₀ hrs_pos.ne', one_smul]
        have hin_v : inner ℝ v n_hat = r_scale * inner ℝ (r_scale⁻¹ • v) n_hat := by
          conv_lhs => rw [← hv_resc]
          rw [real_inner_smul_left]
        have hnorm_v : ‖v‖ = r_scale * ‖r_scale⁻¹ • v‖ := by
          conv_lhs => rw [← hv_resc]
          rw [norm_smul, Real.norm_of_nonneg hrs_pos.le]
        have h1 : r_scale * ((1 - δ) * s) < inner ℝ v n_hat := by
          rw [hin_v]
          exact mul_lt_mul_of_pos_left h_in hrs_pos
        have h2 : r_scale * ((1 - δ) * s) < ‖v‖ := by
          rw [hnorm_v]
          exact mul_lt_mul_of_pos_left h_low hrs_pos
        exact hv_not ⟨(hv.trans_le hX_ge_vesc).trans h1, hX_ge_vesc.trans h2.le⟩
      dsimp [f]
      rw [unitBump_eq_zero_of_notMem_ball c hr_pos hw_not_ball, mul_zero, mul_zero]
    rw [h_set_eq]
    let G_in : Point3 → ℝ := fun w => inner ℝ w n_hat * unitBump c hr_pos w
    have h_eq : (fun v : Point3 => inner ℝ v n_hat * f v) =
        (fun v : Point3 => (n * r_scale * (r_scale ^ 3)⁻¹) * G_in (r_scale⁻¹ • v)) := by
      ext v
      have hv_resc : r_scale • (r_scale⁻¹ • v) = v := by
        rw [smul_smul, mul_inv_cancel₀ hrs_pos.ne', one_smul]
      have hin_v : inner ℝ v n_hat = r_scale * inner ℝ (r_scale⁻¹ • v) n_hat := by
        conv_lhs => rw [← hv_resc]
        rw [real_inner_smul_left]
      dsimp [f, G_in]
      rw [hin_v]
      ring
    rw [h_eq, integral_const_mul, integral_comp_inv_smul_point3 G_in hrs_pos.le]
    dsimp only [G_in]
    have h_cancel : (n * r_scale * (r_scale ^ 3)⁻¹) *
        (r_scale ^ 3 * ∫ w : Point3, inner ℝ w n_hat * unitBump c hr_pos w) =
        (n * r_scale) * ∫ w : Point3, inner ℝ w n_hat * unitBump c hr_pos w := by
      have := hrs_pos.ne'
      field
    rw [h_cancel]
    have h_flux_ge : n * (r_scale * ((1 - δ) * s)) ≤
        (n * r_scale) * ∫ w : Point3, inner ℝ w n_hat * unitBump c hr_pos w := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left h_wn_ge (mul_nonneg hn.le hrs_pos.le)
    exact h_eps_ineq.trans h_flux_ge

/-- **Theorem 5(b) [3/4] (Smooth compactly supported `C_c^∞(ℝ³)` `ε`-approximants with exact moments):**
For every `n, m, k_B, T_kin, v_esc > 0`, unit normal `‖n̂‖ = 1`, and `ε > 0`, there exists a
smooth compactly supported (`ContDiff ℝ ∞`, `HasCompactSupport`) non-negative velocity density
`f : ℝ³ → ℝ` with exact prescribed moments `(n, T_kin)` whose escaping flux exceeds the envelope
minus `ε` (passage from smooth densities to finite measures and supremum equality are not checked here). -/
theorem thm_5b_part3_smooth_supremum
    {n_hat : Point3} {n m k_B T_kin v_esc ε : ℝ}
    (hn_hat : ‖n_hat‖ = 1)
    (hn : 0 < n) (hm : 0 < m) (hkB : 0 < k_B) (hT : 0 < T_kin) (hv : 0 < v_esc) (hε : 0 < ε) :
    ∃ f : Point3 → ℝ,
      ContDiff ℝ ∞ f ∧
      HasCompactSupport f ∧
      (∀ v, 0 ≤ f v) ∧
      (∫ v : Point3, f v) = n ∧
      (∫ v : Point3, (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * f v) = (3 / 2 : ℝ) * n * k_B * T_kin ∧
      n * min (Real.sqrt (3 * k_B * T_kin / m)) (3 * k_B * T_kin / (m * v_esc)) - ε ≤
        ∫ v in escapeCone n_hat v_esc, inner ℝ v n_hat * f v := by
  let s := Real.sqrt (3 * k_B * T_kin / m)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity : 0 < 3 * k_B * T_kin / m)
  have hs_sq : s ^ 2 = 3 * k_B * T_kin / m :=
    Real.sq_sqrt (by positivity : 0 ≤ 3 * k_B * T_kin / m)
  have hb2_eq : 3 * k_B * T_kin / (m * v_esc) = s ^ 2 / v_esc := by
    rw [hs_sq, div_div]
  rcases le_or_gt s v_esc with hs_le_v | hv_lt_s
  · have hmin : min (Real.sqrt (3 * k_B * T_kin / m)) (3 * k_B * T_kin / (m * v_esc)) =
        s ^ 2 / v_esc := by
      change min s (3 * k_B * T_kin / (m * v_esc)) = s ^ 2 / v_esc
      rw [hb2_eq]
      exact min_eq_right ((div_le_iff₀ hv).2 (by nlinarith [hs_pos, hs_le_v]))
    rw [hmin]
    exact smooth_supremum_subsonic hn_hat hn hm hv hε hs_pos hs_sq hs_le_v
  · have hmin : min (Real.sqrt (3 * k_B * T_kin / m)) (3 * k_B * T_kin / (m * v_esc)) = s := by
      change min s (3 * k_B * T_kin / (m * v_esc)) = s
      rw [hb2_eq]
      exact min_eq_left ((le_div_iff₀ hv).2 (by nlinarith [hs_pos, hv_lt_s]))
    rw [hmin]
    exact smooth_supremum_supersonic hn_hat hn hm hv hε hs_pos hs_sq hv_lt_s

private lemma equipotential_hydrodynamic_bridge
    (m Φ_L Φ_exo : ℝ)
    {α : Type*} [MeasurableSpace α] {S_exo : Set α} {σ_exo : Measure α}
    {j_out j_in j_bound q_out q_in q_bound : α → ℝ}
    (hj_out : IntegrableOn j_out S_exo σ_exo)
    (hj_in : IntegrableOn j_in S_exo σ_exo)
    (hj_bound : IntegrableOn j_bound S_exo σ_exo)
    (hq_out : IntegrableOn q_out S_exo σ_exo)
    (hq_in : IntegrableOn q_in S_exo σ_exo)
    (hq_bound : IntegrableOn q_bound S_exo σ_exo)
    (hq_ge : ∀ x ∈ S_exo, m * (Φ_L - Φ_exo) * j_out x ≤ q_out x)
    (hin_zero : ∀ x ∈ S_exo, j_in x = 0 ∧ q_in x = 0)
    (hj_bound_zero : (∫ x in S_exo, j_bound x ∂σ_exo) = 0)
    (hq_bound_nonneg : 0 ≤ ∫ x in S_exo, q_bound x ∂σ_exo) :
    (∫ x in S_exo, (q_out x + q_in x + q_bound x) ∂σ_exo) ≥
      (m * ∫ x in S_exo, (j_out x + j_in x + j_bound x) ∂σ_exo) * (Φ_L - Φ_exo) := by
  have h_jin_zero : (∫ x in S_exo, j_in x ∂σ_exo) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun x hx => (hin_zero x hx).1)
  have h_qin_zero : (∫ x in S_exo, q_in x ∂σ_exo) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun x hx => (hin_zero x hx).2)
  have hj12 : IntegrableOn (fun x => j_out x + j_in x) S_exo σ_exo := hj_out.add hj_in
  have hq12 : IntegrableOn (fun x => q_out x + q_in x) S_exo σ_exo := hq_out.add hq_in
  have hj_total : (∫ x in S_exo, (j_out x + j_in x + j_bound x) ∂σ_exo) =
      ∫ x in S_exo, j_out x ∂σ_exo := by
    rw [integral_add hj12.integrable hj_bound.integrable,
      integral_add hj_out.integrable hj_in.integrable, h_jin_zero, hj_bound_zero]
    ring
  have hq_total : (∫ x in S_exo, (q_out x + q_in x + q_bound x) ∂σ_exo) =
      (∫ x in S_exo, q_out x ∂σ_exo) + (∫ x in S_exo, q_bound x ∂σ_exo) := by
    rw [integral_add hq12.integrable hq_bound.integrable,
      integral_add hq_out.integrable hq_in.integrable, h_qin_zero]
    ring
  have hq_out_ge : m * (Φ_L - Φ_exo) * (∫ x in S_exo, j_out x ∂σ_exo) ≤
      ∫ x in S_exo, q_out x ∂σ_exo := by
    rw [← integral_const_mul]
    exact setIntegral_mono_of_forall
      (hj_out.integrable.const_mul (m * (Φ_L - Φ_exo))) hq_out hq_ge
  change (m * ∫ x in S_exo, (j_out x + j_in x + j_bound x) ∂σ_exo) * (Φ_L - Φ_exo) ≤
    ∫ x in S_exo, (q_out x + q_in x + q_bound x) ∂σ_exo
  rw [hj_total, hq_total]
  have hid : (m * ∫ x in S_exo, j_out x ∂σ_exo) * (Φ_L - Φ_exo) =
      m * (Φ_L - Φ_exo) * (∫ x in S_exo, j_out x ∂σ_exo) := by ring
  linarith [hid, hq_out_ge, hq_bound_nonneg]

private lemma local_kinetic_energy_lower_bound
    (μ : Measure Point3) [IsFiniteMeasure μ]
    (n_hat : Point3) {m v_esc Φ_L Φ_exo : ℝ}
    (hm : 0 < m) (hv : 0 < v_esc)
    (hvesc : v_esc ^ 2 = 2 * (Φ_L - Φ_exo))
    (hMom3_int : Integrable (fun v : Point3 => ‖v‖ ^ 3) μ)
    (hMom1_int : Integrable (fun v : Point3 => ‖v‖) μ) :
    qEsc μ n_hat m v_esc ≥ (1 / 2 : ℝ) * m * v_esc ^ 2 * jEsc μ n_hat v_esc ∧
    qEsc μ n_hat m v_esc ≥ m * (Φ_L - Φ_exo) * jEsc μ n_hat v_esc := by
  have h_inner_int : Integrable (fun v : Point3 => inner ℝ v n_hat) μ := by
    refine (hMom1_int.mul_const ‖n_hat‖).mono'
      (continuous_inner_const n_hat).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm v n_hat
  have h_q_int : Integrable (fun v : Point3 =>
      (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * inner ℝ v n_hat) μ := by
    refine (hMom3_int.const_mul ((1 / 2 : ℝ) * m * ‖n_hat‖)).mono'
      ((continuous_const.mul continuous_norm_sq).mul
        (continuous_inner_const n_hat)).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * m * ‖v‖ ^ 2)]
    have hcs : |inner ℝ v n_hat| ≤ ‖v‖ * ‖n_hat‖ := abs_real_inner_le_norm v n_hat
    calc
      (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * |inner ℝ v n_hat|
          ≤ (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * (‖v‖ * ‖n_hat‖) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (1 / 2 : ℝ) * m * ‖n_hat‖ * ‖v‖ ^ 3 := by ring
  have h_local1 : (1 / 2 : ℝ) * m * v_esc ^ 2 * jEsc μ n_hat v_esc ≤
      qEsc μ n_hat m v_esc := by
    rw [jEsc, qEsc, ← integral_const_mul]
    refine setIntegral_mono_on
      (h_inner_int.const_mul ((1 / 2 : ℝ) * m * v_esc ^ 2)).integrableOn
      h_q_int.integrableOn
      (measurableSet_escapeCone n_hat v_esc)
      (fun v hmem => ?_)
    have hsq : v_esc ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [hv, hmem.2]
    have h1 : ((1 / 2 : ℝ) * m) * v_esc ^ 2 ≤ ((1 / 2 : ℝ) * m) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    exact mul_le_mul_of_nonneg_right h1 hmem.1.le
  have h_local2 : m * (Φ_L - Φ_exo) * jEsc μ n_hat v_esc ≤ qEsc μ n_hat m v_esc := by
    have hid : m * (Φ_L - Φ_exo) * jEsc μ n_hat v_esc =
        (1 / 2 : ℝ) * m * v_esc ^ 2 * jEsc μ n_hat v_esc := by
      rw [hvesc]
      ring
    rw [hid]
    exact h_local1
  exact ⟨h_local1, h_local2⟩

/-- **Theorem 5(b) [4/4] (Local kinetic-energy bound and abstract constant-`Φ_exo` pre-split bridge):**
1. Locally, `q_esc ≥ ½ m v_esc² j_esc = m (Φ_L - Φ_exo) j_esc` whenever `v_esc² = 2 (Φ_L - Φ_exo)`
   and the first and third moments (`hMom1_int`, `hMom3_int`) are integrable.
2. On an abstract space `S_exo` with constant `Φ_exo`, for finite velocity measures `μ_exo x` with
   integrable first and third moments and integrable pre-split fluxes `j_in, j_bound, q_in, q_bound`
   unconnected to `μ_exo` satisfying both inward-zero conditions (`j_in = 0`, `q_in = 0` on `S_exo`)
   and both integrated bound-population conditions (`∫ j_bound = 0`, `∫ q_bound ≥ 0`), proves the
   sum inequality `∫ (q_esc + q_in + q_bound) ≥ (m ∫ (j_esc + j_in + j_bound)) (Φ_L - Φ_exo)`. -/
theorem thm_5b_part4_energy_and_hydrodynamic_bridge
    (μ : Measure Point3) [IsFiniteMeasure μ]
    {n_hat : Point3} {m v_esc Φ_L Φ_exo : ℝ}
    (hm : 0 < m) (hv : 0 < v_esc)
    (hvesc : v_esc ^ 2 = 2 * (Φ_L - Φ_exo))
    (hMom3_int : Integrable (fun v : Point3 => ‖v‖ ^ 3) μ)
    (hMom1_int : Integrable (fun v : Point3 => ‖v‖) μ) :
    qEsc μ n_hat m v_esc ≥ (1 / 2 : ℝ) * m * v_esc ^ 2 * jEsc μ n_hat v_esc ∧
    qEsc μ n_hat m v_esc ≥ m * (Φ_L - Φ_exo) * jEsc μ n_hat v_esc ∧
    ∀ {α : Type*} [MeasurableSpace α] {S_exo : Set α} {σ_exo : Measure α}
      (μ_exo : α → Measure Point3) (n_exo : α → Point3)
      {j_in j_bound q_in q_bound : α → ℝ},
      (∀ x ∈ S_exo, IsFiniteMeasure (μ_exo x)) →
      (∀ x ∈ S_exo, Integrable (fun v : Point3 => ‖v‖ ^ 3) (μ_exo x)) →
      (∀ x ∈ S_exo, Integrable (fun v : Point3 => ‖v‖) (μ_exo x)) →
      IntegrableOn (fun x => jEsc (μ_exo x) (n_exo x) v_esc) S_exo σ_exo →
      IntegrableOn j_in S_exo σ_exo →
      IntegrableOn j_bound S_exo σ_exo →
      IntegrableOn (fun x => qEsc (μ_exo x) (n_exo x) m v_esc) S_exo σ_exo →
      IntegrableOn q_in S_exo σ_exo →
      IntegrableOn q_bound S_exo σ_exo →
      (∀ x ∈ S_exo, j_in x = 0 ∧ q_in x = 0) →
      (∫ x in S_exo, j_bound x ∂σ_exo) = 0 →
      0 ≤ (∫ x in S_exo, q_bound x ∂σ_exo) →
      (∫ x in S_exo, (qEsc (μ_exo x) (n_exo x) m v_esc + q_in x + q_bound x) ∂σ_exo) ≥
        (m * ∫ x in S_exo, (jEsc (μ_exo x) (n_exo x) v_esc + j_in x + j_bound x) ∂σ_exo) *
          (Φ_L - Φ_exo) := by
  have hloc := local_kinetic_energy_lower_bound μ n_hat hm hv hvesc hMom3_int hMom1_int
  refine ⟨hloc.1, hloc.2, ?_⟩
  intro α inst S_exo σ_exo μ_exo n_exo j_in j_bound q_in q_bound
    hfin hm3 hm1 hj_out hj_in hj_bound hq_out hq_in hq_bound hin_zero hj_b hq_b
  have hpt : ∀ x ∈ S_exo,
      m * (Φ_L - Φ_exo) * jEsc (μ_exo x) (n_exo x) v_esc ≤ qEsc (μ_exo x) (n_exo x) m v_esc := by
    intro x hx
    have : IsFiniteMeasure (μ_exo x) := hfin x hx
    exact (local_kinetic_energy_lower_bound (μ_exo x) (n_exo x) hm hv hvesc (hm3 x hx) (hm1 x hx)).2
  exact @equipotential_hydrodynamic_bridge m Φ_L Φ_exo α inst S_exo σ_exo
    (fun x => jEsc (μ_exo x) (n_exo x) v_esc) j_in j_bound
    (fun x => qEsc (μ_exo x) (n_exo x) m v_esc) q_in q_bound
    hj_out hj_in hj_bound hq_out hq_in hq_bound hpt hin_zero hj_b hq_b

end AtmosphericEscape.Proofs

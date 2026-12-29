-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AtmosphericEscape.Defs.Basic
public import AtmosphericEscape.Examples.Witnesses
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Theorem 3(3) & Appendix A.2: Closed-Form Planetary Dipole Shielding Integral `S_dip`

Proves directly from Mathlib v4.37.1 (integral and properties of `S_dip` only):
1. Elementary evaluation of `(1/ξ) * (1 + ∫_{1/ξ}^1 (u² (1 - √(1 - u)))⁻¹ du) = S_dip(ξ)`
   for every `ξ ≥ 1`.
2. `S_dip 1 = 1` and `S_dip ξ < ξ` strictly for every `ξ > 1`.
3. Large-magnetosphere asymptotic expansion
   `S_dip(ξ) = ξ - 1/2 + (9 - 2 ln(4ξ)) / (16ξ) + O(ξ⁻²)` as `ξ → ∞`.
-/

@[expose] public section

namespace AtmosphericEscape.Proofs

open MeasureTheory Filter Topology AtmosphericEscape.Examples

/-- Auxiliary antiderivative `P(s) = 1/(4(1-s)²) + 1/(4(1+s)) + (1/8) ln((1-s)/(1+s))` on `[0, 1)`. -/
private noncomputable def dipoleP (s : ℝ) : ℝ :=
  1 / (4 * (1 - s) ^ 2) + 1 / (4 * (1 + s)) + (1 / 8 : ℝ) * Real.log ((1 - s) / (1 + s))

private lemma hasDerivAt_dipoleP {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasDerivAt dipoleP (2 * s / ((1 - s ^ 2) ^ 2 * (1 - s))) s := by
  have h1ms : 0 < 1 - s := by linarith
  have h1ps : 0 < 1 + s := by linarith
  have h1ms2 : 1 - s ^ 2 ≠ 0 := by nlinarith
  have hd1 : HasDerivAt (fun t => 1 - t) (-1) s := (hasDerivAt_id s).const_sub 1
  have hd2 : HasDerivAt (fun t => 1 + t) 1 s := (hasDerivAt_id s).const_add 1
  have hterm1 : HasDerivAt (fun t => 1 / (4 * (1 - t) ^ 2)) (1 / (2 * (1 - s) ^ 3)) s := by
    have hp : HasDerivAt (fun t => 4 * (1 - t) ^ 2) (4 * (2 * (1 - s) ^ 1 * (-1))) s := by
      have := (hd1.pow 2).const_mul (4 : ℝ)
      simpa using this
    have hne : 4 * (1 - s) ^ 2 ≠ 0 := by positivity
    have hinv := (hasDerivAt_const s (1 : ℝ)).div hp hne
    convert hinv using 1
    field_simp [h1ms.ne']
    ring
  have hterm2 : HasDerivAt (fun t => 1 / (4 * (1 + t))) (-1 / (4 * (1 + s) ^ 2)) s := by
    have hp : HasDerivAt (fun t => 4 * (1 + t)) (4 * 1) s := hd2.const_mul (4 : ℝ)
    have hne : 4 * (1 + s) ≠ 0 := by positivity
    have hinv := (hasDerivAt_const s (1 : ℝ)).div hp hne
    convert hinv using 1
    field_simp [h1ps.ne']
    ring
  have hterm3 : HasDerivAt (fun t => (1 / 8 : ℝ) * Real.log ((1 - t) / (1 + t)))
      ((1 / 8 : ℝ) * (-2 / ((1 - s) * (1 + s)))) s := by
    have hq : HasDerivAt (fun t => (1 - t) / (1 + t)) ((-1 * (1 + s) - (1 - s) * 1) / (1 + s) ^ 2) s :=
      hd1.div hd2 h1ps.ne'
    have hq_ne : (1 - s) / (1 + s) ≠ 0 := div_ne_zero h1ms.ne' h1ps.ne'
    have hlog := (hq.log hq_ne).const_mul (1 / 8 : ℝ)
    convert hlog using 1
    field_simp [h1ms.ne', h1ps.ne']
    ring
  have hall := (hterm1.add hterm2).add hterm3
  refine hall.congr_deriv ?_
  have hfac : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
  rw [hfac]
  field_simp [h1ms.ne', h1ps.ne']
  ring

private lemma dipole_integral_eq {ξ : ℝ} (hξ : 1 ≤ ξ) :
    (1 / ξ) * (1 + ∫ u in (1 / ξ)..1, (u ^ 2 * (1 - Real.sqrt (1 - u)))⁻¹) = S_dip ξ := by
  rcases eq_or_lt_of_le hξ with rfl | hξ_gt
  · simp [S_dip_at_one]
  have hξ_pos : 0 < ξ := by linarith
  have ha_lt : 1 / ξ < 1 := (div_lt_one hξ_pos).mpr hξ_gt
  have ha_pos : 0 < 1 / ξ := div_pos one_pos hξ_pos
  let f : ℝ → ℝ := fun u => (u ^ 2 * (1 - Real.sqrt (1 - u)))⁻¹
  let F : ℝ → ℝ := fun u => -dipoleP (Real.sqrt (1 - u))
  have hsqrt_lt : ∀ u ∈ Set.Icc (1 / ξ) 1, Real.sqrt (1 - u) < 1 := by
    intro u hu
    have h1mu_lt : 1 - u < 1 := by linarith [hu.1, ha_pos]
    calc Real.sqrt (1 - u) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith [hu.2]) h1mu_lt
      _ = 1 := Real.sqrt_one
  have hf_cont : ContinuousOn f (Set.Icc (1 / ξ) 1) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
    have hs_lt : Real.sqrt (1 - u) < 1 := hsqrt_lt u hu
    have hden : u ^ 2 * (1 - Real.sqrt (1 - u)) ≠ 0 := by
      have : 0 < 1 - Real.sqrt (1 - u) := by linarith
      positivity
    have hsq : ContinuousAt (fun t => Real.sqrt (1 - t)) u :=
      (continuousAt_const.sub continuousAt_id).sqrt
    exact (((continuousAt_id.pow 2).mul (continuousAt_const.sub hsq)).inv₀ hden).continuousWithinAt
  have hF_cont : ContinuousOn F (Set.Icc (1 / ξ) 1) := by
    intro u hu
    have hs_lt : Real.sqrt (1 - u) < 1 := hsqrt_lt u hu
    have hs_nn : 0 ≤ Real.sqrt (1 - u) := Real.sqrt_nonneg _
    have h1ms : 1 - Real.sqrt (1 - u) ≠ 0 := by linarith
    have h1ps : 1 + Real.sqrt (1 - u) ≠ 0 := by linarith
    have hsq : ContinuousAt (fun t => Real.sqrt (1 - t)) u :=
      (continuousAt_const.sub continuousAt_id).sqrt
    have hP_cont : ContinuousAt dipoleP (Real.sqrt (1 - u)) := by
      unfold dipoleP
      have h1 : ContinuousAt (fun s => 1 / (4 * (1 - s) ^ 2)) (Real.sqrt (1 - u)) :=
        continuousAt_const.div (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2))
          (by positivity)
      have h2 : ContinuousAt (fun s => 1 / (4 * (1 + s))) (Real.sqrt (1 - u)) :=
        continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
          (by positivity)
      have h3 : ContinuousAt (fun s => (1 / 8 : ℝ) * Real.log ((1 - s) / (1 + s)))
          (Real.sqrt (1 - u)) :=
        continuousAt_const.mul
          (((continuousAt_const.sub continuousAt_id).div
            (continuousAt_const.add continuousAt_id) h1ps).log (div_ne_zero h1ms h1ps))
      exact (h1.add h2).add h3
    exact (hP_cont.comp (f := fun t => Real.sqrt (1 - t)) hsq).neg.continuousWithinAt
  have hF_deriv : ∀ u ∈ Set.Ioo (1 / ξ) 1, HasDerivAt F (f u) u := by
    intro u hu
    have hu_pos : 0 < u := lt_trans ha_pos hu.1
    have h1mu_pos : 0 < 1 - u := by linarith [hu.2]
    have hs_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr h1mu_pos
    have hs_lt : Real.sqrt (1 - u) < 1 := hsqrt_lt u ⟨hu.1.le, hu.2.le⟩
    have hsq_deriv : HasDerivAt (fun t => Real.sqrt (1 - t)) (-1 / (2 * Real.sqrt (1 - u))) u :=
      ((hasDerivAt_id u).const_sub 1).sqrt h1mu_pos.ne'
    have hP_deriv := hasDerivAt_dipoleP hs_pos.le hs_lt
    have hcomp := (hP_deriv.comp u hsq_deriv).neg
    refine hcomp.congr_deriv ?_
    have hsq : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt h1mu_pos.le
    have h1ms : 1 - Real.sqrt (1 - u) ≠ 0 := by linarith
    simp only [f]
    rw [hsq]
    field_simp [hu_pos.ne', hs_pos.ne', h1ms]
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha_lt.le hF_cont hF_deriv
    (hf_cont.intervalIntegrable_of_Icc ha_lt.le)
  rw [hint]
  -- Evaluate `F 1 - F (1 / ξ) = dipoleP s₀ - dipoleP 0`
  set s₀ := Real.sqrt (1 - 1 / ξ) with hs₀_def
  have h1m_pos : 0 < 1 - 1 / ξ := by linarith
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr h1m_pos
  have hs₀_lt : s₀ < 1 := hsqrt_lt (1 / ξ) ⟨le_rfl, ha_lt.le⟩
  have hs₀_sq : s₀ ^ 2 = 1 - 1 / ξ := Real.sq_sqrt h1m_pos.le
  have h1ms₀ : 0 < 1 - s₀ := by linarith
  have h1ps₀ : 0 < 1 + s₀ := by linarith
  have hprod : (1 - s₀) * (1 + s₀) = 1 / ξ := by nlinarith [hs₀_sq]
  have hP0 : dipoleP 0 = 1 / 2 := by
    unfold dipoleP
    norm_num
  have hF1 : F 1 = -(1 / 2) := by
    simp only [F, sub_self, Real.sqrt_zero, hP0]
  have hlog_eq : Real.log ((1 - s₀) / (1 + s₀)) = -2 * Real.arcosh (Real.sqrt ξ) := by
    have hsqrtξ_pos : 0 < Real.sqrt ξ := Real.sqrt_pos.mpr hξ_pos
    have hsqrtξ_sq : Real.sqrt ξ ^ 2 = ξ := Real.sq_sqrt hξ_pos.le
    have hξm1_nn : 0 ≤ ξ - 1 := by linarith
    have hsum_pos : 0 < Real.sqrt ξ + Real.sqrt (ξ - 1) := by positivity
    have hfac : Real.sqrt ξ * s₀ = Real.sqrt (ξ - 1) := by
      rw [hs₀_def, ← Real.sqrt_mul hξ_pos.le]
      congr 1
      field_simp [hξ_pos.ne']
    have hratio : (1 - s₀) / (1 + s₀) = ((Real.sqrt ξ + Real.sqrt (ξ - 1)) ^ 2)⁻¹ := by
      have h1 : (1 - s₀) / (1 + s₀) = (1 / ξ) / (1 + s₀) ^ 2 := by
        have hξp : (1 - s₀) * (1 + s₀) * ξ = 1 := by
          have := congrArg (· * ξ) hprod
          field_simp [hξ_pos.ne'] at this
          linarith
        field_simp [h1ps₀.ne', hξ_pos.ne']
        linarith
      rw [h1]
      have h2 : ξ * (1 + s₀) ^ 2 = (Real.sqrt ξ + Real.sqrt (ξ - 1)) ^ 2 := by
        calc ξ * (1 + s₀) ^ 2 = (Real.sqrt ξ * (1 + s₀)) ^ 2 := by rw [mul_pow, hsqrtξ_sq]
          _ = (Real.sqrt ξ + Real.sqrt ξ * s₀) ^ 2 := by ring
          _ = (Real.sqrt ξ + Real.sqrt (ξ - 1)) ^ 2 := by rw [hfac]
      rw [← h2]
      field_simp [hξ_pos.ne', h1ps₀.ne']
    rw [hratio, Real.log_inv, Real.log_pow, Real.arcosh, hsqrtξ_sq]
    ring
  have hterm1 : 1 / (4 * ξ * (1 - s₀) ^ 2) = ξ / 2 * (1 + s₀) - 1 / 4 := by
    have h1 : (1 - s₀) * (ξ * (1 + s₀)) = 1 := by
      have := congrArg (· * ξ) hprod
      field_simp [hξ_pos.ne'] at this
      linarith
    have h2 : (1 - s₀) ^ 2 * (ξ * (1 + s₀)) ^ 2 = 1 := by
      calc (1 - s₀) ^ 2 * (ξ * (1 + s₀)) ^ 2 = ((1 - s₀) * (ξ * (1 + s₀))) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [h1]
        _ = 1 := one_pow 2
    have h3 : (1 + s₀) ^ 2 = 2 - 1 / ξ + 2 * s₀ := by nlinarith [hs₀_sq]
    field_simp [hξ_pos.ne', h1ms₀.ne']
    nlinarith [h2, h3, hs₀_sq, hprod]
  have hterm2 : 1 / (4 * ξ * (1 + s₀)) = (1 - s₀) / 4 := by
    field_simp [hξ_pos.ne', h1ps₀.ne']
    have := congrArg (· * ξ) hprod
    field_simp [hξ_pos.ne'] at this
    linarith
  simp only [F, hF1, sub_neg_eq_add]
  unfold dipoleP S_dip
  rw [hlog_eq]
  have halg : (1 / ξ) * (1 + (-(1 / 2) + (1 / (4 * (1 - s₀) ^ 2) + 1 / (4 * (1 + s₀)) +
      (1 / 8 : ℝ) * (-2 * Real.arcosh (Real.sqrt ξ))))) =
      1 / (4 * ξ * (1 - s₀) ^ 2) + 1 / (4 * ξ * (1 + s₀)) + 1 / (2 * ξ) -
      1 / (4 * ξ) * Real.arcosh (Real.sqrt ξ) := by
    field_simp [hξ_pos.ne', h1ms₀.ne', h1ps₀.ne']
    ring
  rw [halg, hterm1, hterm2]
  ring

private lemma dipole_lt_self {ξ : ℝ} (hξ : 1 < ξ) : S_dip ξ < ξ := by
  rw [← dipole_integral_eq hξ.le]
  have hξ_pos : 0 < ξ := by linarith
  have ha_lt : 1 / ξ < 1 := (div_lt_one hξ_pos).mpr hξ
  have ha_pos : 0 < 1 / ξ := div_pos one_pos hξ_pos
  let f : ℝ → ℝ := fun u => (u ^ 2 * (1 - Real.sqrt (1 - u)))⁻¹
  let g : ℝ → ℝ := fun u => 2 / u ^ 3
  have hf_cont : ContinuousOn f (Set.Icc (1 / ξ) 1) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
    have hs_lt : Real.sqrt (1 - u) < 1 := by
      calc Real.sqrt (1 - u) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith [hu.2]) (by linarith [hu.1, ha_pos])
        _ = 1 := Real.sqrt_one
    have hden : u ^ 2 * (1 - Real.sqrt (1 - u)) ≠ 0 := by
      have : 0 < 1 - Real.sqrt (1 - u) := by linarith
      positivity
    exact (((continuousAt_id.pow 2).mul
      (continuousAt_const.sub (continuousAt_const.sub continuousAt_id).sqrt)).inv₀ hden).continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc (1 / ξ) 1) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
    exact (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 hu_pos.ne')).continuousWithinAt
  have hle : ∀ u ∈ Set.Icc (1 / ξ) 1, f u ≤ g u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
    have h1mu_nn : 0 ≤ 1 - u := by linarith [hu.2]
    have hsqrt_le : Real.sqrt (1 - u) ≤ 1 - u / 2 := by
      rw [Real.sqrt_le_left (by linarith [hu.2])]
      nlinarith
    have h1ms_pos : 0 < 1 - Real.sqrt (1 - u) := by linarith
    have h1ms_ge : u / 2 ≤ 1 - Real.sqrt (1 - u) := by linarith
    simp only [f, g]
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlt_pt : ∃ u ∈ Set.Icc (1 / ξ) 1, f u < g u := by
    refine ⟨1 / ξ, ⟨le_rfl, ha_lt.le⟩, ?_⟩
    have h1ma_nn : 0 ≤ 1 - 1 / ξ := by linarith
    have hsqrt_lt : Real.sqrt (1 - 1 / ξ) < 1 - (1 / ξ) / 2 := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith [sq_pos_of_pos ha_pos]
    have h1ms_pos : 0 < 1 - Real.sqrt (1 - 1 / ξ) := by linarith
    simp only [f, g]
    rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos ha_pos]
  have hint_lt : ∫ u in (1 / ξ)..1, f u < ∫ u in (1 / ξ)..1, g u :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ha_lt
      hf_cont hg_cont (fun u hu => hle u ⟨hu.1.le, hu.2⟩) hlt_pt
  have hg_val : ∫ u in (1 / ξ)..1, g u = ξ ^ 2 - 1 := by
    have hderiv : ∀ u ∈ Set.uIcc (1 / ξ) 1, HasDerivAt (fun t : ℝ => -(t ^ 2)⁻¹) (g u) u := by
      intro u hu
      rw [Set.uIcc_of_le ha_lt.le] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u)
      have h2 := (h1.inv (pow_ne_zero 2 hu_pos.ne')).neg
      refine h2.congr_deriv ?_
      simp only [g]
      field_simp [hu_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hg_cont.intervalIntegrable_of_Icc ha_lt.le)]
    field_simp [hξ_pos.ne']
    ring
  rw [hg_val] at hint_lt
  have hmul := mul_lt_mul_of_pos_left (by linarith : 1 + ∫ u in (1 / ξ)..1, f u < 1 + (ξ ^ 2 - 1)) ha_pos
  have hrhs : (1 / ξ) * (1 + (ξ ^ 2 - 1)) = ξ := by field_simp [hξ_pos.ne']; ring
  linarith

private lemma dipole_asymptotic :
    Asymptotics.IsBigO atTop
      (fun ξ : ℝ => S_dip ξ - (ξ - 1 / 2 + (9 - 2 * Real.log (4 * ξ)) / (16 * ξ)))
      (fun ξ : ℝ => ξ ^ (-2 : ℤ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with ξ hξ
  have hξ_pos : 0 < ξ := by linarith
  set t := 1 / ξ with ht_def
  have ht_pos : 0 < t := div_pos one_pos hξ_pos
  have ht_le : t ≤ 1 / 2 := by
    rw [ht_def, div_le_div_iff₀ hξ_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h1mt_ge : 1 / 2 ≤ 1 - t := by linarith
  have hs_ge : 1 / 2 ≤ Real.sqrt (1 - t) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hs_sq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  -- Part 1: bound `|√(1 - t) - (1 - t/2 - t²/8)| ≤ t³`
  have hsqrt_err : |Real.sqrt (1 - t) - (1 - t / 2 - t ^ 2 / 8)| ≤ t ^ 3 := by
    have hden_ge : 1 ≤ Real.sqrt (1 - t) + (1 - t / 2 - t ^ 2 / 8) := by nlinarith
    have hden_pos : 0 < Real.sqrt (1 - t) + (1 - t / 2 - t ^ 2 / 8) := by linarith
    have hnum : (Real.sqrt (1 - t) - (1 - t / 2 - t ^ 2 / 8)) *
        (Real.sqrt (1 - t) + (1 - t / 2 - t ^ 2 / 8)) = -(t ^ 3 / 8 + t ^ 4 / 64) := by
      nlinarith [hs_sq]
    have hdiff : Real.sqrt (1 - t) - (1 - t / 2 - t ^ 2 / 8) =
        -(t ^ 3 / 8 + t ^ 4 / 64) / (Real.sqrt (1 - t) + (1 - t / 2 - t ^ 2 / 8)) := by
      rw [eq_div_iff hden_pos.ne']
      exact hnum
    rw [hdiff, abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos hden_pos,
      div_le_iff₀ hden_pos]
    have hle_num : t ^ 3 / 8 + t ^ 4 / 64 ≤ t ^ 3 := by
      have ht3 : 0 < t ^ 3 := pow_pos ht_pos 3
      have ht4 : t ^ 4 ≤ t ^ 3 := by
        have : t ^ 4 = t * t ^ 3 := by ring
        rw [this]
        nlinarith
      linarith
    nlinarith [pow_pos ht_pos 3]
  -- Part 2: bound `|arcosh(√ξ) - (1/2) log(4 ξ)| ≤ t`
  have harcosh_err : |Real.arcosh (Real.sqrt ξ) - (1 / 2 : ℝ) * Real.log (4 * ξ)| ≤ t := by
    have hsqrtξ_pos : 0 < Real.sqrt ξ := Real.sqrt_pos.mpr hξ_pos
    have hsqrtξ_sq : Real.sqrt ξ ^ 2 = ξ := Real.sq_sqrt hξ_pos.le
    have hfac : Real.sqrt (ξ - 1) = Real.sqrt ξ * Real.sqrt (1 - t) := by
      rw [← Real.sqrt_mul hξ_pos.le]
      congr 1
      rw [ht_def]
      field_simp [hξ_pos.ne']
    have havg_pos : 0 < (1 + Real.sqrt (1 - t)) / 2 := by linarith
    have havg_le : (1 + Real.sqrt (1 - t)) / 2 ≤ 1 := by
      have : Real.sqrt (1 - t) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      linarith
    have harcosh_split : Real.arcosh (Real.sqrt ξ) =
        (1 / 2 : ℝ) * Real.log (4 * ξ) + Real.log ((1 + Real.sqrt (1 - t)) / 2) := by
      rw [Real.arcosh, hsqrtξ_sq, hfac]
      have harg : Real.sqrt ξ + Real.sqrt ξ * Real.sqrt (1 - t) =
          Real.sqrt (4 * ξ) * ((1 + Real.sqrt (1 - t)) / 2) := by
        have h4 : Real.sqrt (4 * ξ) = 2 * Real.sqrt ξ := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
          have : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [this]
        rw [h4]
        ring
      rw [harg, Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' havg_pos.ne',
        Real.log_sqrt (by positivity)]
      ring
    rw [harcosh_split, add_sub_cancel_left]
    -- `|(log ((1 + √(1-t))/2))| = -log((1 + √(1-t))/2) = log(2 / (1 + √(1-t))) ≤ 2/(1 + √(1-t)) - 1`
    have hlog_nonpos : Real.log ((1 + Real.sqrt (1 - t)) / 2) ≤ 0 :=
      Real.log_nonpos havg_pos.le havg_le
    rw [abs_of_nonpos hlog_nonpos, ← Real.log_inv]
    have hle1 := Real.log_le_sub_one_of_pos (inv_pos.mpr havg_pos)
    have hbound : ((1 + Real.sqrt (1 - t)) / 2)⁻¹ - 1 ≤ t := by
      have h1 : ((1 + Real.sqrt (1 - t)) / 2)⁻¹ - 1 = (1 - Real.sqrt (1 - t)) / (1 + Real.sqrt (1 - t)) := by
        field_simp [havg_pos.ne']
        ring
      rw [h1, div_le_iff₀ (by linarith)]
      have h2 : (1 - Real.sqrt (1 - t)) * (1 + Real.sqrt (1 - t)) = t := by nlinarith [hs_sq]
      have h3 : 1 - Real.sqrt (1 - t) = t / (1 + Real.sqrt (1 - t)) := by
        field_simp [(by linarith : 1 + Real.sqrt (1 - t) ≠ 0)]
        linarith
      rw [h3, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  -- Combine Parts 1 and 2
  have hsplit : S_dip ξ - (ξ - 1 / 2 + (9 - 2 * Real.log (4 * ξ)) / (16 * ξ)) =
      (ξ / 2 - 1 / 4) * (Real.sqrt (1 - t) - (1 - t / 2 - t ^ 2 / 8)) +
      (-(1 / (4 * ξ)) * (Real.arcosh (Real.sqrt ξ) - (1 / 2 : ℝ) * Real.log (4 * ξ))) +
      1 / (32 * ξ ^ 2) := by
    unfold S_dip
    rw [← ht_def]
    field_simp [hξ_pos.ne']
    rw [ht_def]
    field_simp [hξ_pos.ne']
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hsplit]
  have hzpow : ξ ^ (-2 : ℤ) = t ^ 2 := by
    rw [zpow_neg, zpow_two, ht_def]
    field_simp [hξ_pos.ne']
  rw [hzpow, abs_of_pos (sq_pos_of_pos ht_pos)]
  have h1 : |(ξ / 2 - 1 / 4) * (Real.sqrt (1 - t) - (1 - t / 2 - t ^ 2 / 8))| ≤ (1 / 2 : ℝ) * t ^ 2 := by
    rw [abs_mul, abs_of_pos (by linarith)]
    calc (ξ / 2 - 1 / 4) * |Real.sqrt (1 - t) - (1 - t / 2 - t ^ 2 / 8)|
        ≤ (ξ / 2) * t ^ 3 := by nlinarith [hsqrt_err, pow_pos ht_pos 3]
      _ = (1 / 2 : ℝ) * t ^ 2 := by rw [ht_def]; field_simp [hξ_pos.ne']
  have h2 : |-(1 / (4 * ξ)) * (Real.arcosh (Real.sqrt ξ) - (1 / 2 : ℝ) * Real.log (4 * ξ))| ≤
      (1 / 4 : ℝ) * t ^ 2 := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
    calc 1 / (4 * ξ) * |Real.arcosh (Real.sqrt ξ) - 1 / 2 * Real.log (4 * ξ)|
        ≤ 1 / (4 * ξ) * t := mul_le_mul_of_nonneg_left harcosh_err (by positivity)
      _ = (1 / 4 : ℝ) * t ^ 2 := by rw [ht_def]; field_simp [hξ_pos.ne']
  have h3 : |1 / (32 * ξ ^ 2)| = (1 / 32 : ℝ) * t ^ 2 := by
    rw [abs_of_pos (by positivity), ht_def]
    field_simp [hξ_pos.ne']
  have habs1 := abs_add_le
    ((ξ / 2 - 1 / 4) * (Real.sqrt (1 - t) - (1 - t / 2 - t ^ 2 / 8)) +
      -(1 / (4 * ξ)) * (Real.arcosh (Real.sqrt ξ) - (1 / 2 : ℝ) * Real.log (4 * ξ)))
    (1 / (32 * ξ ^ 2))
  have habs2 := abs_add_le
    ((ξ / 2 - 1 / 4) * (Real.sqrt (1 - t) - (1 - t / 2 - t ^ 2 / 8)))
    (-(1 / (4 * ξ)) * (Real.arcosh (Real.sqrt ξ) - (1 / 2 : ℝ) * Real.log (4 * ξ)))
  linarith [habs1, habs2, h1, h2, h3, sq_pos_of_pos ht_pos]

/-- **Theorem 3(3) & Appendix A.2 (Closed form for `ξ ≥ 1` and properties of `S_dip` integral):**
For every `ξ = R_A / R₀ ≥ 1`:
1. The exact dipole integral evaluates in elementary closed form to `S_dip ξ`.
2. `S_dip 1 = 1` and `S_dip ξ < ξ` strictly for every `ξ > 1`.
3. Large-magnetosphere asymptotic expansion:
   `S_dip(ξ) = ξ - 1/2 + (9 - 2 ln(4ξ)) / (16ξ) + O(ξ⁻²)` as `ξ → ∞`. -/
theorem thm_3_part3_dipole_closed_form :
    (∀ ξ : ℝ, 1 ≤ ξ →
      (1 / ξ) * (1 + ∫ u in (1 / ξ)..1, (u ^ 2 * (1 - Real.sqrt (1 - u)))⁻¹) = S_dip ξ) ∧
    S_dip 1 = 1 ∧
    (∀ ξ : ℝ, 1 < ξ → S_dip ξ < ξ) ∧
    Asymptotics.IsBigO atTop
      (fun ξ : ℝ => S_dip ξ - (ξ - 1 / 2 + (9 - 2 * Real.log (4 * ξ)) / (16 * ξ)))
      (fun ξ : ℝ => ξ ^ (-2 : ℤ)) :=
  ⟨fun _ hξ => dipole_integral_eq hξ, S_dip_at_one, fun _ hξ => dipole_lt_self hξ, dipole_asymptotic⟩

end AtmosphericEscape.Proofs

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AtmosphericEscape.Defs.Basic
public import AtmosphericEscape.Examples.Witnesses
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Theorem 1(2), 1(5) & Appendix A.1: Scalar Cardano Cubic Envelope and Ballistic Supremum Bounds
-/

@[expose] public section

namespace AtmosphericEscape.Proofs

open MeasureTheory Filter Topology AtmosphericEscape.Examples

/-! ### Elementary Calculus and Monotonicity Helpers -/

private lemma monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ D, HasDerivAt f (f' x) x) (hnonneg : ∀ x ∈ D, 0 ≤ f' x) :
    MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hnonneg x (interior_subset hx))

private lemma antitoneOn_of_hasDerivAt_nonpos {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ D, HasDerivAt f (f' x) x) (hnonpos : ∀ x ∈ D, f' x ≤ 0) :
    AntitoneOn f D :=
  antitoneOn_of_hasDerivWithinAt_nonpos hD
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hnonpos x (interior_subset hx))

private lemma cube_strictMono : StrictMono (fun x : ℝ => x ^ 3) := by
  intro a b hab
  have hfac : b ^ 3 - a ^ 3 = (b - a) * ((a + b / 2) ^ 2 + 3 * b ^ 2 / 4) := by ring
  have hba : 0 < b - a := sub_pos.mpr hab
  have hquad : 0 < (a + b / 2) ^ 2 + 3 * b ^ 2 / 4 := by
    rcases eq_or_ne b 0 with rfl | hb
    · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero hab.ne
      have heq : (a + 0 / 2) ^ 2 + 3 * 0 ^ 2 / 4 = a ^ 2 := by ring
      linarith
    · have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      have hsq : 0 ≤ (a + b / 2) ^ 2 := sq_nonneg (a + b / 2)
      linarith
  have hprod : 0 < (b - a) * ((a + b / 2) ^ 2 + 3 * b ^ 2 / 4) := mul_pos hba hquad
  linarith

private lemma cubic_strictMono {Γ : ℝ} (hΓ : 0 < Γ) :
    StrictMono (fun y : ℝ => y + 2 * Γ * y ^ 3) := by
  intro a b hab
  have h3 : a ^ 3 < b ^ 3 := cube_strictMono hab
  have hmul : 2 * Γ * a ^ 3 < 2 * Γ * b ^ 3 :=
    mul_lt_mul_of_pos_left h3 (by positivity)
  linarith

/-! ### Rational and Polynomial Bounds on `Real.log (1 + t)` for `t ≥ 0` -/

private lemma log_one_add_ge_div {t : ℝ} (ht : 0 ≤ t) :
    t / (1 + t) ≤ Real.log (1 + t) := by
  have h1 : 0 < 1 + t := by linarith
  have h2 := Real.one_sub_inv_le_log_of_pos h1
  have h3 : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
  linarith

private lemma log_one_add_ge_pade {t : ℝ} (ht : 0 ≤ t) :
    2 * t / (2 + t) ≤ Real.log (1 + t) := by
  let φ : ℝ → ℝ := fun x => Real.log (1 + x) - 2 * x / (2 + x)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt φ (x ^ 2 / ((1 + x) * (2 + x) ^ 2)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have h1 : 0 < 1 + x := by linarith
    have h2 : 0 < 2 + x := by linarith
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id' x).const_add 1).log h1.ne'
    have hd2 : HasDerivAt (fun y : ℝ => 2 * y / (2 + y))
        ((2 * 1 * (2 + x) - 2 * x * 1) / (2 + x) ^ 2) x :=
      ((hasDerivAt_id' x).const_mul 2).fun_div ((hasDerivAt_id' x).const_add 2) h2.ne'
    exact (hd1.fun_sub hd2).congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn φ (Set.Ici 0) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ici 0) hderiv (fun x hx => by
      have hx0 : 0 ≤ x := hx
      have h1 : 0 < 1 + x := by linarith
      have h2 : 0 < 2 + x := by linarith
      positivity)
  have hle : φ 0 ≤ φ t := hmono Set.self_mem_Ici ht ht
  have hφ0 : φ 0 = 0 := by simp only [φ, add_zero, Real.log_one]; norm_num
  rw [hφ0] at hle
  dsimp only [φ] at hle
  linarith

private lemma log_one_add_le_trap {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t * (2 + t) / (2 * (1 + t)) := by
  let φ : ℝ → ℝ := fun x => x * (2 + x) / (2 * (1 + x)) - Real.log (1 + x)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt φ (x ^ 2 / (2 * (1 + x) ^ 2)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have h1 : 0 < 1 + x := by linarith
    have h2 : 0 < 2 * (1 + x) := by linarith
    have hd_num : HasDerivAt (fun y : ℝ => y * (2 + y)) (1 * (2 + x) + x * 1) x :=
      (hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_add 2)
    have hd_den : HasDerivAt (fun y : ℝ => 2 * (1 + y)) (2 * 1) x :=
      ((hasDerivAt_id' x).const_add 1).const_mul 2
    have hd_rat := hd_num.fun_div hd_den h2.ne'
    have hd_log : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id' x).const_add 1).log h1.ne'
    exact (hd_rat.fun_sub hd_log).congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn φ (Set.Ici 0) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ici 0) hderiv (fun x hx => by
      have hx0 : 0 ≤ x := hx
      have h1 : 0 < 1 + x := by linarith
      positivity)
  have hle : φ 0 ≤ φ t := hmono Set.self_mem_Ici ht ht
  have hφ0 : φ 0 = 0 := by simp only [φ, add_zero, Real.log_one]; norm_num
  rw [hφ0] at hle
  dsimp only [φ] at hle
  linarith

private lemma log_one_add_le_poly3 {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  let φ : ℝ → ℝ := fun x => (x - x ^ 2 / 2 + x ^ 3 / 3) - Real.log (1 + x)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt φ (x ^ 3 / (1 + x)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have h1 : 0 < 1 + x := by linarith
    have hd1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
    have hd2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num)
    have hd3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x :=
      ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by norm_num)
    have hd_poly := (hd1.fun_sub hd2).fun_add hd3
    have hd_log : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id' x).const_add 1).log h1.ne'
    exact (hd_poly.fun_sub hd_log).congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn φ (Set.Ici 0) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ici 0) hderiv (fun x hx => by
      have hx0 : 0 ≤ x := hx
      have h1 : 0 < 1 + x := by linarith
      positivity)
  have hle : φ 0 ≤ φ t := hmono Set.self_mem_Ici ht ht
  have hφ0 : φ 0 = 0 := by simp only [φ, add_zero, Real.log_one]; norm_num
  rw [hφ0] at hle
  dsimp only [φ] at hle
  linarith

private lemma log_one_add_ge_poly4 {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 ≤ Real.log (1 + t) := by
  let φ : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt φ (x ^ 4 / (1 + x)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have h1 : 0 < 1 + x := by linarith
    have hd1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
    have hd2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num)
    have hd3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x :=
      ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by norm_num)
    have hd4 : HasDerivAt (fun y : ℝ => y ^ 4 / 4) (x ^ 3) x :=
      ((hasDerivAt_pow 4 x).div_const 4).congr_deriv (by norm_num)
    have hd_poly := ((hd1.fun_sub hd2).fun_add hd3).fun_sub hd4
    have hd_log : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id' x).const_add 1).log h1.ne'
    exact (hd_log.fun_sub hd_poly).congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn φ (Set.Ici 0) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ici 0) hderiv (fun x hx => by
      have hx0 : 0 ≤ x := hx
      have h1 : 0 < 1 + x := by linarith
      positivity)
  have hle : φ 0 ≤ φ t := hmono Set.self_mem_Ici ht ht
  have hφ0 : φ 0 = 0 := by simp only [φ, add_zero, Real.log_one]; norm_num
  rw [hφ0] at hle
  dsimp only [φ] at hle
  linarith

/-! ### Part 1(2) Helpers: Envelope, Cardano Root, and Uniform `1.0714` Ratio -/

private lemma cardano_envelope (Γ y : ℝ) (hΓ : 0 ≤ Γ) (_hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (htrans : 1 - y ≥ transcRHS Γ y) : y + 2 * Γ * y ^ 3 ≤ 1 := by
  unfold transcRHS at htrans
  by_cases hz : Γ * y ^ 2 = 0
  · have hcube : y + 2 * Γ * y ^ 3 = y + 2 * y * (Γ * y ^ 2) := by ring
    rw [hz] at hcube
    linarith
  · rw [ite_eq_right hz] at htrans
    let z := Γ * y ^ 2
    have hz_nonneg : 0 ≤ z := by positivity
    have hz_pos : 0 < z := lt_of_le_of_ne hz_nonneg (Ne.symm hz)
    have hpade : 2 * (1 / z) / (2 + 1 / z) ≤ Real.log (1 + 1 / z) :=
      log_one_add_ge_pade (by positivity)
    have hmul : z * (2 * (1 / z) / (2 + 1 / z)) ≤ z * Real.log (1 + 1 / z) :=
      mul_le_mul_of_nonneg_left hpade hz_pos.le
    have h2z1 : 0 < 2 * z + 1 := by linarith
    have h2_1z : 0 < 2 + 1 / z := by positivity
    have hrat : z * (2 * (1 / z) / (2 + 1 / z)) = 2 * z / (2 * z + 1) := by
      field_simp
    have hdiv_le : 2 * z / (2 * z + 1) ≤ 1 - y := by
      dsimp only [z] at hmul hrat ⊢
      linarith
    have hclear : 2 * z ≤ (1 - y) * (2 * z + 1) := (div_le_iff₀ h2z1).mp hdiv_le
    have hid : y + 2 * Γ * y ^ 3 = y + 2 * y * z := by dsimp only [z]; ring
    linarith

private lemma cardanoRoot_cubic {Γ : ℝ} (hΓ : 0 < Γ) :
    cardanoRoot Γ + 2 * Γ * (cardanoRoot Γ) ^ 3 = 1 := by
  let A : ℝ := 1 / (4 * Γ)
  let R : ℝ := 1 / (16 * Γ ^ 2) + 1 / (216 * Γ ^ 3)
  let D : ℝ := Real.sqrt R
  let u : ℝ := realCbrt (A + D)
  let v : ℝ := realCbrt (A - D)
  have hcr : cardanoRoot Γ = u + v := rfl
  have hu3 : u ^ 3 = A + D := realCbrt_pow_three (A + D)
  have hv3 : v ^ 3 = A - D := realCbrt_pow_three (A - D)
  have hR_nonneg : 0 ≤ R := by dsimp only [R]; positivity
  have hD2 : D ^ 2 = R := Real.sq_sqrt hR_nonneg
  have huv3 : (u * v) ^ 3 = (-1 / (6 * Γ)) ^ 3 := by
    calc (u * v) ^ 3 = u ^ 3 * v ^ 3 := by ring
    _ = (A + D) * (A - D) := by rw [hu3, hv3]
    _ = A ^ 2 - D ^ 2 := by ring
    _ = (1 / (4 * Γ)) ^ 2 - (1 / (16 * Γ ^ 2) + 1 / (216 * Γ ^ 3)) := by
          rw [hD2]
    _ = (-1 / (6 * Γ)) ^ 3 := by field_simp; ring
  have huv : u * v = -1 / (6 * Γ) := cube_strictMono.injective huv3
  have hu_add_v3 : u ^ 3 + v ^ 3 = 1 / (2 * Γ) := by
    calc u ^ 3 + v ^ 3 = (A + D) + (A - D) := by rw [hu3, hv3]
    _ = 2 * (1 / (4 * Γ)) := by dsimp only [A]; ring
    _ = 1 / (2 * Γ) := by field_simp; ring
  rw [hcr]
  have hexp : (u + v) ^ 3 = (u ^ 3 + v ^ 3) + 3 * (u * v) * (u + v) := by ring
  rw [hexp, hu_add_v3, huv]
  field_simp
  ring

private def cRatio : ℝ := 1.0714

private noncomputable def zPeak : ℝ := 1 / (8 * cRatio ^ 4 - 6 * cRatio ^ 2)

private noncomputable def aFunc (z : ℝ) : ℝ :=
  1 - z * Real.log (1 + 1 / z)

private noncomputable def HFunc (z : ℝ) : ℝ :=
  (cRatio + 2 * cRatio ^ 3 * z) * aFunc z

private noncomputable def RFunc (z : ℝ) : ℝ :=
  ((1 + 2 * cRatio ^ 2) + 4 * cRatio ^ 2 * z) / ((1 + z) * (1 + 4 * cRatio ^ 2 * z))

private noncomputable def GFunc (z : ℝ) : ℝ :=
  RFunc z - Real.log (1 + 1 / z)

private lemma hasDerivAt_log_one_add_inv {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x : ℝ => Real.log (1 + 1 / x)) (-1 / (z * (1 + z))) z := by
  have hz1 : 0 < 1 + z := by linarith
  have hz1' : 0 < z + 1 := by linarith
  have h1z : 0 < 1 + 1 / z := by positivity
  have hinv : HasDerivAt (fun x : ℝ => 1 / x) ((0 * z - 1 * 1) / z ^ 2) z :=
    (hasDerivAt_const _ _ : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 z).fun_div
      (hasDerivAt_id' z) hz.ne'
  exact ((hinv.const_add 1).log h1z.ne').congr_deriv (by field_simp; ring)

private lemma hasDerivAt_aFunc {z : ℝ} (hz : 0 < z) :
    HasDerivAt aFunc (1 / (1 + z) - Real.log (1 + 1 / z)) z := by
  have hz1 : 0 < 1 + z := by linarith
  have hz1' : 0 < z + 1 := by linarith
  have hmul : HasDerivAt (fun x : ℝ => x * Real.log (1 + 1 / x))
      (1 * Real.log (1 + 1 / z) + z * (-1 / (z * (1 + z)))) z :=
    (hasDerivAt_id' z).fun_mul (hasDerivAt_log_one_add_inv hz)
  have hsub : HasDerivAt aFunc
      (0 - (1 * Real.log (1 + 1 / z) + z * (-1 / (z * (1 + z))))) z := by
    unfold aFunc
    exact (hasDerivAt_const _ _ : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 z).fun_sub hmul
  exact hsub.congr_deriv (by field_simp; ring)

private lemma antitoneOn_aFunc : AntitoneOn aFunc (Set.Ioi 0) := by
  refine antitoneOn_of_hasDerivAt_nonpos (convex_Ioi 0)
    (fun z hz => hasDerivAt_aFunc hz) ?_
  intro z hz
  have hz_pos : 0 < z := hz
  have hz1 : 0 < 1 + z := by linarith
  have hz1' : 0 < z + 1 := by linarith
  have h1z : 0 < 1 + 1 / z := by positivity
  have hge := log_one_add_ge_div (by positivity : 0 ≤ 1 / z)
  have heq : (1 / z) / (1 + 1 / z) = 1 / (1 + z) := by field_simp; ring
  linarith

private lemma hasDerivAt_GFunc {z : ℝ} (hz : 0 < z) :
    HasDerivAt GFunc
      ((1 - (8 * cRatio ^ 4 - 6 * cRatio ^ 2) * z) /
        (z * (1 + z) ^ 2 * (1 + 4 * cRatio ^ 2 * z) ^ 2)) z := by
  have hc : 0 < cRatio := by unfold cRatio; norm_num
  have hz1 : 0 < 1 + z := by linarith
  have hz4 : 0 < 1 + 4 * cRatio ^ 2 * z := by positivity
  have hden : 0 < (1 + z) * (1 + 4 * cRatio ^ 2 * z) := mul_pos hz1 hz4
  have hd_num : HasDerivAt (fun y : ℝ => (1 + 2 * cRatio ^ 2) + 4 * cRatio ^ 2 * y)
      (4 * cRatio ^ 2 * 1) z :=
    ((hasDerivAt_id' z).const_mul (4 * cRatio ^ 2)).const_add (1 + 2 * cRatio ^ 2)
  have hd_den : HasDerivAt (fun y : ℝ => (1 + y) * (1 + 4 * cRatio ^ 2 * y))
      (1 * (1 + 4 * cRatio ^ 2 * z) + (1 + z) * (4 * cRatio ^ 2 * 1)) z :=
    ((hasDerivAt_id' z).const_add 1).fun_mul
      (((hasDerivAt_id' z).const_mul (4 * cRatio ^ 2)).const_add 1)
  have hd_R : HasDerivAt RFunc
      (((4 * cRatio ^ 2 * 1) * ((1 + z) * (1 + 4 * cRatio ^ 2 * z)) -
        ((1 + 2 * cRatio ^ 2) + 4 * cRatio ^ 2 * z) *
          (1 * (1 + 4 * cRatio ^ 2 * z) + (1 + z) * (4 * cRatio ^ 2 * 1))) /
        ((1 + z) * (1 + 4 * cRatio ^ 2 * z)) ^ 2) z := by
    unfold RFunc
    exact hd_num.fun_div hd_den hden.ne'
  have hd_G : HasDerivAt GFunc
      ((((4 * cRatio ^ 2 * 1) * ((1 + z) * (1 + 4 * cRatio ^ 2 * z)) -
        ((1 + 2 * cRatio ^ 2) + 4 * cRatio ^ 2 * z) *
          (1 * (1 + 4 * cRatio ^ 2 * z) + (1 + z) * (4 * cRatio ^ 2 * 1))) /
        ((1 + z) * (1 + 4 * cRatio ^ 2 * z)) ^ 2) -
        (-1 / (z * (1 + z)))) z := by
    unfold GFunc
    exact hd_R.fun_sub (hasDerivAt_log_one_add_inv hz)
  exact hd_G.congr_deriv (by field_simp; ring)

private lemma monotoneOn_GFunc_le_peak : MonotoneOn GFunc (Set.Ioc 0 zPeak) := by
  refine monotoneOn_of_hasDerivAt_nonneg (convex_Ioc 0 zPeak)
    (fun x hx => hasDerivAt_GFunc hx.1) ?_
  intro x hx
  have hx_pos : 0 < x := hx.1
  have hx_le : x ≤ zPeak := hx.2
  have hc : 0 < cRatio := by unfold cRatio; norm_num
  have hcoeff : 0 < 8 * cRatio ^ 4 - 6 * cRatio ^ 2 := by unfold cRatio; norm_num
  have hmul : (8 * cRatio ^ 4 - 6 * cRatio ^ 2) * x ≤
      (8 * cRatio ^ 4 - 6 * cRatio ^ 2) * zPeak :=
    mul_le_mul_of_nonneg_left hx_le hcoeff.le
  have hpeak_eq : (8 * cRatio ^ 4 - 6 * cRatio ^ 2) * zPeak = 1 := by
    unfold zPeak cRatio; norm_num
  have hnum : 0 ≤ 1 - (8 * cRatio ^ 4 - 6 * cRatio ^ 2) * x := by linarith
  have hx1 : 0 < 1 + x := by linarith
  have hx4 : 0 < 1 + 4 * cRatio ^ 2 * x := by positivity
  have hden : 0 < x * (1 + x) ^ 2 * (1 + 4 * cRatio ^ 2 * x) ^ 2 := by positivity
  exact div_nonneg hnum hden.le

private lemma antitoneOn_GFunc_ge_peak : AntitoneOn GFunc (Set.Ici zPeak) := by
  have hpeak_pos : 0 < zPeak := by unfold zPeak cRatio; norm_num
  refine antitoneOn_of_hasDerivAt_nonpos (convex_Ici zPeak)
    (fun x hx => hasDerivAt_GFunc (hpeak_pos.trans_le hx)) ?_
  intro x hx
  have hx_le : zPeak ≤ x := hx
  have hx_pos : 0 < x := hpeak_pos.trans_le hx_le
  have hc : 0 < cRatio := by unfold cRatio; norm_num
  have hcoeff : 0 < 8 * cRatio ^ 4 - 6 * cRatio ^ 2 := by unfold cRatio; norm_num
  have hmul : (8 * cRatio ^ 4 - 6 * cRatio ^ 2) * zPeak ≤
      (8 * cRatio ^ 4 - 6 * cRatio ^ 2) * x :=
    mul_le_mul_of_nonneg_left hx_le hcoeff.le
  have hpeak_eq : (8 * cRatio ^ 4 - 6 * cRatio ^ 2) * zPeak = 1 := by
    unfold zPeak cRatio; norm_num
  have hnum : 1 - (8 * cRatio ^ 4 - 6 * cRatio ^ 2) * x ≤ 0 := by linarith
  have hx1 : 0 < 1 + x := by linarith
  have hx4 : 0 < 1 + 4 * cRatio ^ 2 * x := by positivity
  have hden : 0 < x * (1 + x) ^ 2 * (1 + 4 * cRatio ^ 2 * x) ^ 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg hnum hden.le

private lemma hasDerivAt_HFunc {z : ℝ} (hz : 0 < z) :
    HasDerivAt HFunc (cRatio * (1 + 4 * cRatio ^ 2 * z) * GFunc z) z := by
  have hc : 0 < cRatio := by unfold cRatio; norm_num
  have hz1 : 0 < 1 + z := by linarith
  have hz4 : 0 < 1 + 4 * cRatio ^ 2 * z := by positivity
  have hden : 0 < (1 + z) * (1 + 4 * cRatio ^ 2 * z) := mul_pos hz1 hz4
  have hd_lin : HasDerivAt (fun y : ℝ => cRatio + 2 * cRatio ^ 3 * y)
      (2 * cRatio ^ 3 * 1) z :=
    ((hasDerivAt_id' z).const_mul (2 * cRatio ^ 3)).const_add cRatio
  have hd_H : HasDerivAt HFunc
      ((2 * cRatio ^ 3 * 1) * aFunc z +
        (cRatio + 2 * cRatio ^ 3 * z) * (1 / (1 + z) - Real.log (1 + 1 / z))) z := by
    unfold HFunc
    exact hd_lin.fun_mul (hasDerivAt_aFunc hz)
  exact hd_H.congr_deriv (by unfold GFunc RFunc aFunc; field_simp; ring)

private lemma GFunc_z1_nonpos : GFunc (25 / 186) ≤ 0 := by
  have hsplit : Real.log (1 + 1 / (25 / 186 : ℝ)) =
      3 * Real.log 2 + Real.log (1 + 11 / 200) := by
    have hnum : (1 : ℝ) + 1 / (25 / 186 : ℝ) = (2 : ℝ) ^ 3 * (1 + 11 / 200) := by norm_num
    have hpow : Real.log ((2 : ℝ) ^ 3) = 3 * Real.log 2 := by
      rw [Real.log_pow]; norm_num
    rw [hnum, Real.log_mul (by norm_num) (by norm_num), hpow]
  have hlog2 : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
  have hpoly : (11 / 200 : ℝ) - (11 / 200) ^ 2 / 2 + (11 / 200) ^ 3 / 3 - (11 / 200) ^ 4 / 4 ≤
      Real.log (1 + 11 / 200) := log_one_add_ge_poly4 (by norm_num)
  have hlog_lb :
      3 * (0.6931471803 : ℝ) +
        ((11 / 200 : ℝ) - (11 / 200) ^ 2 / 2 + (11 / 200) ^ 3 / 3 - (11 / 200) ^ 4 / 4) ≤
      Real.log (1 + 1 / (25 / 186 : ℝ)) := by
    rw [hsplit]
    linarith
  have hnum_le : RFunc (25 / 186) ≤
      3 * (0.6931471803 : ℝ) +
        ((11 / 200 : ℝ) - (11 / 200) ^ 2 / 2 + (11 / 200) ^ 3 / 3 - (11 / 200) ^ 4 / 4) := by
    unfold RFunc cRatio
    norm_num
  unfold GFunc
  linarith

private noncomputable def logZ2Upper : ℝ :=
  3 * (0.6931471808 : ℝ) + ((22 / 401 : ℝ) - (22 / 401) ^ 2 / 2 + (22 / 401) ^ 3 / 3)

private lemma log_z2_le : Real.log (1 + 1 / (401 / 2983 : ℝ)) ≤ logZ2Upper := by
  have hsplit : Real.log (1 + 1 / (401 / 2983 : ℝ)) =
      3 * Real.log 2 + Real.log (1 + 22 / 401) := by
    have hnum : (1 : ℝ) + 1 / (401 / 2983 : ℝ) = (2 : ℝ) ^ 3 * (1 + 22 / 401) := by norm_num
    have hpow : Real.log ((2 : ℝ) ^ 3) = 3 * Real.log 2 := by
      rw [Real.log_pow]; norm_num
    rw [hnum, Real.log_mul (by norm_num) (by norm_num), hpow]
  have hlog2 : Real.log 2 ≤ (0.6931471808 : ℝ) := Real.log_two_lt_d9.le
  have hpoly : Real.log (1 + 22 / 401) ≤
      (22 / 401 : ℝ) - (22 / 401) ^ 2 / 2 + (22 / 401) ^ 3 / 3 :=
    log_one_add_le_poly3 (by norm_num)
  rw [hsplit]
  unfold logZ2Upper
  linarith

private lemma GFunc_z2_nonneg : 0 ≤ GFunc (401 / 2983) := by
  have hU : logZ2Upper ≤ RFunc (401 / 2983) := by
    unfold logZ2Upper RFunc cRatio; norm_num
  have hL := log_z2_le
  unfold GFunc
  linarith

private lemma aFunc_z2_pos : 0 < aFunc (401 / 2983) := by
  have hU : (401 / 2983 : ℝ) * logZ2Upper < 1 := by
    unfold logZ2Upper; norm_num
  have hL : (401 / 2983 : ℝ) * Real.log (1 + 1 / (401 / 2983 : ℝ)) ≤
      (401 / 2983 : ℝ) * logZ2Upper :=
    mul_le_mul_of_nonneg_left log_z2_le (by norm_num)
  unfold aFunc
  linarith

private lemma H_cross_ge_one :
    1 ≤ (cRatio + 2 * cRatio ^ 3 * (25 / 186)) * aFunc (401 / 2983) := by
  have hL : 1 - (401 / 2983 : ℝ) * logZ2Upper ≤ aFunc (401 / 2983) := by
    have hm : (401 / 2983 : ℝ) * Real.log (1 + 1 / (401 / 2983 : ℝ)) ≤
        (401 / 2983 : ℝ) * logZ2Upper :=
      mul_le_mul_of_nonneg_left log_z2_le (by norm_num)
    unfold aFunc
    linarith
  have hc_pos : 0 ≤ cRatio + 2 * cRatio ^ 3 * (25 / 186) := by
    unfold cRatio; norm_num
  have hnum : 1 ≤ (cRatio + 2 * cRatio ^ 3 * (25 / 186)) *
      (1 - (401 / 2983 : ℝ) * logZ2Upper) := by
    unfold cRatio logZ2Upper; norm_num
  exact hnum.trans (mul_le_mul_of_nonneg_left hL hc_pos)

private lemma GFunc_seven_nonneg : 0 ≤ GFunc 7 := by
  have hpoly : Real.log (1 + 1 / (7 : ℝ)) ≤
      (1 / 7 : ℝ) - (1 / 7) ^ 2 / 2 + (1 / 7) ^ 3 / 3 :=
    log_one_add_le_poly3 (by norm_num)
  have hnum : (1 / 7 : ℝ) - (1 / 7) ^ 2 / 2 + (1 / 7) ^ 3 / 3 ≤ RFunc 7 := by
    unfold RFunc cRatio; norm_num
  unfold GFunc
  linarith

private lemma H_c_ge_one {z : ℝ} (hz : 0 < z) : 1 ≤ HFunc z := by
  let z₁ : ℝ := 25 / 186
  let z₂ : ℝ := 401 / 2983
  have h_cross_Icc : ∀ x ∈ Set.Icc z₁ z₂, 1 ≤ HFunc x := by
    intro x hx
    have hx_ge : z₁ ≤ x := hx.1
    have hx_le : x ≤ z₂ := hx.2
    have hx_pos : 0 < x := by dsimp only [z₁] at hx_ge; linarith
    have hz2_pos : 0 < z₂ := by dsimp only [z₂]; norm_num
    have ha_le : aFunc z₂ ≤ aFunc x := antitoneOn_aFunc hx_pos hz2_pos hx_le
    have ha_pos : 0 ≤ aFunc z₂ := aFunc_z2_pos.le
    have hc3_pos : 0 ≤ 2 * cRatio ^ 3 := by unfold cRatio; norm_num
    have hlin_le : cRatio + 2 * cRatio ^ 3 * z₁ ≤ cRatio + 2 * cRatio ^ 3 * x := by
      have hm : 2 * cRatio ^ 3 * z₁ ≤ 2 * cRatio ^ 3 * x :=
        mul_le_mul_of_nonneg_left hx_ge hc3_pos
      linarith
    have hlin_pos : 0 ≤ cRatio + 2 * cRatio ^ 3 * z₁ := by
      dsimp only [z₁]; unfold cRatio; norm_num
    have hmul : (cRatio + 2 * cRatio ^ 3 * z₁) * aFunc z₂ ≤
        (cRatio + 2 * cRatio ^ 3 * x) * aFunc x :=
      mul_le_mul hlin_le ha_le ha_pos (hlin_pos.trans hlin_le)
    exact H_cross_ge_one.trans hmul
  have hHz1 : 1 ≤ HFunc z₁ :=
    h_cross_Icc z₁ ⟨le_rfl, by dsimp only [z₁, z₂]; norm_num⟩
  have hHz2 : 1 ≤ HFunc z₂ :=
    h_cross_Icc z₂ ⟨by dsimp only [z₁, z₂]; norm_num, le_rfl⟩
  rcases le_or_gt z z₁ with hz_le1 | hz_gt1
  · have h_anti_1 : AntitoneOn HFunc (Set.Ioc 0 z₁) := by
      refine antitoneOn_of_hasDerivAt_nonpos (convex_Ioc 0 z₁)
        (fun x hx => hasDerivAt_HFunc hx.1) ?_
      intro x hx
      have hx_pos : 0 < x := hx.1
      have hx_le : x ≤ z₁ := hx.2
      have hz1_peak : z₁ ≤ zPeak := by dsimp only [z₁]; unfold zPeak cRatio; norm_num
      have hGx : GFunc x ≤ GFunc z₁ :=
        monotoneOn_GFunc_le_peak ⟨hx_pos, hx_le.trans hz1_peak⟩
          ⟨by dsimp only [z₁]; norm_num, hz1_peak⟩ hx_le
      have hGx0 : GFunc x ≤ 0 := hGx.trans GFunc_z1_nonpos
      have hc : 0 < cRatio := by unfold cRatio; norm_num
      have hfac : 0 ≤ cRatio * (1 + 4 * cRatio ^ 2 * x) := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos hfac hGx0
    exact hHz1.trans (h_anti_1 ⟨hz, hz_le1⟩ ⟨by dsimp only [z₁]; norm_num, le_rfl⟩ hz_le1)
  · rcases le_or_gt z z₂ with hz_le2 | hz_gt2
    · exact h_cross_Icc z ⟨hz_gt1.le, hz_le2⟩
    · rcases le_or_gt z 7 with hz_le7 | hz_gt7
      · have h_mono_27 : MonotoneOn HFunc (Set.Icc z₂ 7) := by
          have hz2_pos : 0 < z₂ := by dsimp only [z₂]; norm_num
          refine monotoneOn_of_hasDerivAt_nonneg (convex_Icc z₂ 7)
            (fun x hx => hasDerivAt_HFunc (hz2_pos.trans_le hx.1)) ?_
          intro x hx
          have hx_ge : z₂ ≤ x := hx.1
          have hx_le : x ≤ 7 := hx.2
          have hx_pos : 0 < x := hz2_pos.trans_le hx_ge
          have hGx0 : 0 ≤ GFunc x := by
            rcases le_or_gt x zPeak with hxp | hxp
            · have hz2_peak : z₂ ≤ zPeak := by
                dsimp only [z₂]; unfold zPeak cRatio; norm_num
              have hle := monotoneOn_GFunc_le_peak ⟨hz2_pos, hz2_peak⟩ ⟨hx_pos, hxp⟩ hx_ge
              exact GFunc_z2_nonneg.trans hle
            · have h7_peak : zPeak ≤ 7 := by unfold zPeak cRatio; norm_num
              have hle := antitoneOn_GFunc_ge_peak hxp.le h7_peak hx_le
              exact GFunc_seven_nonneg.trans hle
          have hc : 0 < cRatio := by unfold cRatio; norm_num
          exact mul_nonneg (by positivity) hGx0
        exact hHz2.trans
          (h_mono_27 ⟨le_rfl, by dsimp only [z₂]; norm_num⟩ ⟨hz_gt2.le, hz_le7⟩ hz_gt2.le)
      · have hz1' : 0 < z + 1 := by linarith
        have h1z : 0 < 1 + 1 / z := by positivity
        have htrap := log_one_add_le_trap (by positivity : 0 ≤ 1 / z)
        have hmul_log : z * Real.log (1 + 1 / z) ≤ (2 * z + 1) / (2 * (z + 1)) := by
          have hm := mul_le_mul_of_nonneg_left htrap hz.le
          have hr : z * ((1 / z) * (2 + 1 / z) / (2 * (1 + 1 / z))) =
              (2 * z + 1) / (2 * (z + 1)) := by field_simp
          linarith
        have ha_ge : 1 / (2 * (z + 1)) ≤ aFunc z := by
          have hr : 1 - (2 * z + 1) / (2 * (z + 1)) = 1 / (2 * (z + 1)) := by
            field_simp; ring
          unfold aFunc
          linarith
        have hc : 0 < cRatio := by unfold cRatio; norm_num
        have hlin_pos : 0 ≤ cRatio + 2 * cRatio ^ 3 * z := by positivity
        have hH_ge : (cRatio + 2 * cRatio ^ 3 * z) / (2 * (z + 1)) ≤ HFunc z := by
          have hm := mul_le_mul_of_nonneg_left ha_ge hlin_pos
          have hr : (cRatio + 2 * cRatio ^ 3 * z) * (1 / (2 * (z + 1))) =
              (cRatio + 2 * cRatio ^ 3 * z) / (2 * (z + 1)) := by ring
          unfold HFunc
          linarith
        have hc3 : (2.45 : ℝ) ≤ 2 * cRatio ^ 3 := by unfold cRatio; norm_num
        have hc1 : (1 : ℝ) ≤ cRatio := by unfold cRatio; norm_num
        have hz_mul : (2.45 : ℝ) * z ≤ 2 * cRatio ^ 3 * z :=
          mul_le_mul_of_nonneg_right hc3 hz.le
        have hone_le : 1 ≤ (cRatio + 2 * cRatio ^ 3 * z) / (2 * (z + 1)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        exact hone_le.trans hH_ge

/-- **Theorem 1(2) & Appendix A.1 (Direct scalar Cardano cubic consequence and 1.0714 uniform ratio):**
1. For any `Γ ≥ 0` and `y ∈ [0, 1]`, the scalar premise `1 - y ≥ transcRHS Γ y` (separately proved
   for finite-volume steady shells in `thm_1_transcendental`) implies `y + 2 Γ y³ ≤ 1`.
2. For every `Γ > 0`, `cardanoRoot Γ` is the unique positive root of `y + 2 Γ y³ = 1` (in `(0, 1)`),
   and for any transcendental root `y_* ∈ (0, 1)` satisfying `1 - y_* = transcRHS Γ y_*`,
   `1 ≤ cardanoRoot Γ / y_* ≤ 1.0714` uniformly on `(0, ∞)` (without asymptotic matching). -/
theorem thm_1_part2_cardano_envelope_and_ratio :
    (∀ Γ y : ℝ, 0 ≤ Γ → 0 ≤ y → y ≤ 1 → 1 - y ≥ transcRHS Γ y → y + 2 * Γ * y ^ 3 ≤ 1) ∧
    (∀ Γ : ℝ, 0 < Γ →
      0 < cardanoRoot Γ ∧ cardanoRoot Γ < 1 ∧
      cardanoRoot Γ + 2 * Γ * (cardanoRoot Γ) ^ 3 = 1 ∧
      (∀ y : ℝ, 0 < y → y + 2 * Γ * y ^ 3 = 1 → y = cardanoRoot Γ) ∧
      (∀ y_star : ℝ, 0 < y_star → y_star < 1 → 1 - y_star = transcRHS Γ y_star →
        1 ≤ cardanoRoot Γ / y_star ∧ cardanoRoot Γ / y_star ≤ 1.0714)) := by
  refine ⟨cardano_envelope, ?_⟩
  intro Γ hΓ
  have hroot : cardanoRoot Γ + 2 * Γ * (cardanoRoot Γ) ^ 3 = 1 := cardanoRoot_cubic hΓ
  have hpos : 0 < cardanoRoot Γ := by
    have h0 : (0 : ℝ) + 2 * Γ * (0 : ℝ) ^ 3 <
        cardanoRoot Γ + 2 * Γ * (cardanoRoot Γ) ^ 3 := by
      rw [hroot]; norm_num
    exact (cubic_strictMono hΓ).lt_iff_lt.mp h0
  have hlt1 : cardanoRoot Γ < 1 := by
    have h1 : cardanoRoot Γ + 2 * Γ * (cardanoRoot Γ) ^ 3 <
        (1 : ℝ) + 2 * Γ * (1 : ℝ) ^ 3 := by
      rw [hroot]
      have hr : (1 : ℝ) + 2 * Γ * (1 : ℝ) ^ 3 = 1 + 2 * Γ := by ring
      linarith
    exact (cubic_strictMono hΓ).lt_iff_lt.mp h1
  have huniq : ∀ y : ℝ, 0 < y → y + 2 * Γ * y ^ 3 = 1 → y = cardanoRoot Γ := by
    intro y _ hy
    exact (cubic_strictMono hΓ).injective (hy.trans hroot.symm)
  refine ⟨hpos, hlt1, hroot, huniq, ?_⟩
  intro y_star hy_pos hy_lt htrans
  constructor
  · have henv : y_star + 2 * Γ * y_star ^ 3 ≤ 1 :=
      cardano_envelope Γ y_star hΓ.le hy_pos.le hy_lt.le (le_of_eq htrans.symm)
    rw [← hroot] at henv
    have hle : y_star ≤ cardanoRoot Γ := (cubic_strictMono hΓ).le_iff_le.mp henv
    exact (one_le_div₀ hy_pos).mpr hle
  · let z : ℝ := Γ * y_star ^ 2
    have hz : 0 < z := by positivity
    have htr : transcRHS Γ y_star = z * Real.log (1 + 1 / z) := by
      unfold transcRHS
      exact ite_eq_right hz.ne'
    have hy_eq : y_star = aFunc z := by
      unfold aFunc
      linarith
    have hH : 1 ≤ HFunc z := H_c_ge_one hz
    have hcub_ge : cardanoRoot Γ + 2 * Γ * (cardanoRoot Γ) ^ 3 ≤
        (1.0714 * y_star) + 2 * Γ * (1.0714 * y_star) ^ 3 := by
      rw [hroot]
      have hid : (1.0714 * y_star) + 2 * Γ * (1.0714 * y_star) ^ 3 = HFunc z := by
        calc (1.0714 * y_star) + 2 * Γ * (1.0714 * y_star) ^ 3
            = (cRatio + 2 * cRatio ^ 3 * z) * y_star := by
              unfold cRatio; dsimp only [z]; ring
        _ = HFunc z := by unfold HFunc; rw [hy_eq]
      rw [hid]
      exact hH
    have hle : cardanoRoot Γ ≤ 1.0714 * y_star :=
      (cubic_strictMono hΓ).le_iff_le.mp hcub_ge
    exact (div_le_iff₀ hy_pos).mpr hle

/-! ### Part 1(5) Helpers: Cold Ballistic Euler Sharpness and Asymptotics -/

private def ballisticSet (Γ : ℝ) : Set ℝ :=
  {y : ℝ | 0 < y ∧ ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ballisticEq Γ k y}

private lemma exists_ballisticEq {Γ k : ℝ} (hΓ : 0 < Γ) (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ y : ℝ, 0 < y ∧ y ≤ 1 - k ∧ ballisticEq Γ k y := by
  let f : ℝ → ℝ := fun y => y + k + Γ * y ^ 2 * Real.log (1 + y / k)
  have hab : (0 : ℝ) ≤ 1 - k := by linarith
  have hf_cont : ContinuousOn f (Set.Icc 0 (1 - k)) := by
    intro y hy
    have hy0 : 0 ≤ y := hy.1
    have harg : 0 < 1 + y / k := by positivity
    have hc1 : ContinuousAt (fun x : ℝ => x + k) y :=
      continuousAt_id.add continuousAt_const
    have hc2 : ContinuousAt (fun x : ℝ => Γ * x ^ 2) y :=
      continuousAt_const.mul (continuousAt_id.pow 2)
    have hc_arg : ContinuousAt (fun x : ℝ => 1 + x / k) y :=
      continuousAt_const.add (continuousAt_id.div_const k)
    have hc3 : ContinuousAt (fun x : ℝ => Real.log (1 + x / k)) y :=
      hc_arg.log harg.ne'
    exact (hc1.add (hc2.mul hc3)).continuousWithinAt
  have hf0 : f 0 = k := by simp [f]
  have hf1 : 1 ≤ f (1 - k) := by
    have hdiv : 0 ≤ (1 - k) / k := div_nonneg (by linarith) hk0.le
    have hlog : 0 ≤ Real.log (1 + (1 - k) / k) := Real.log_nonneg (by linarith)
    have hterm : 0 ≤ Γ * (1 - k) ^ 2 * Real.log (1 + (1 - k) / k) :=
      mul_nonneg (by positivity) hlog
    dsimp only [f]
    linarith
  have hmem : (1 : ℝ) ∈ Set.Icc (f 0) (f (1 - k)) := ⟨by rw [hf0]; exact hk1.le, hf1⟩
  rcases intermediate_value_Icc hab hf_cont hmem with ⟨y, hy_Icc, hfy⟩
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, hf0] at hfy
    linarith
  have hy_pos : 0 < y := lt_of_le_of_ne hy_Icc.1 (Ne.symm hy_ne)
  exact ⟨y, hy_pos, hy_Icc.2, hfy⟩

private lemma ballistic_mem_le_one {Γ y : ℝ} (hΓ : 0 < Γ) (hy : y ∈ ballisticSet Γ) :
    y ≤ 1 := by
  rcases hy with ⟨hy_pos, k, hk0, _, heq⟩
  unfold ballisticEq at heq
  have hdiv : 0 ≤ y / k := div_nonneg hy_pos.le hk0.le
  have hlog : 0 ≤ Real.log (1 + y / k) := Real.log_nonneg (by linarith)
  have hterm : 0 ≤ Γ * y ^ 2 * Real.log (1 + y / k) :=
    mul_nonneg (by positivity) hlog
  linarith

private lemma bddAbove_ballisticSet {Γ : ℝ} (hΓ : 0 < Γ) :
    BddAbove (ballisticSet Γ) :=
  ⟨1, fun _ hy => ballistic_mem_le_one hΓ hy⟩

private lemma ballisticSet_nonempty {Γ : ℝ} (hΓ : 0 < Γ) :
    (ballisticSet Γ).Nonempty := by
  rcases exists_ballisticEq hΓ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) with ⟨y, hy_pos, _, heq⟩
  exact ⟨y, hy_pos, 1 / 2, by norm_num, by norm_num, heq⟩

private lemma ballisticY_pos {Γ : ℝ} (hΓ : 0 < Γ) : 0 < ballisticY Γ := by
  rcases ballisticSet_nonempty hΓ with ⟨y, hy⟩
  exact hy.1.trans_le (le_csSup (bddAbove_ballisticSet hΓ) hy)

private lemma ballisticY_le_one {Γ : ℝ} (hΓ : 0 < Γ) : ballisticY Γ ≤ 1 :=
  csSup_le (ballisticSet_nonempty hΓ) (fun _ hy => ballistic_mem_le_one hΓ hy)

private lemma rpow_neg_third_cube {a : ℝ} (ha : 0 < a) :
    (a ^ (-(1 : ℝ) / 3)) ^ 3 = a⁻¹ := by
  rw [← Real.rpow_mul_natCast ha.le (-(1 : ℝ) / 3) 3]
  have hexp : (-(1 : ℝ) / 3) * (3 : ℕ) = (-1 : ℝ) := by norm_num
  rw [hexp, Real.rpow_neg_one]

private lemma ballistic_mem_le_rpow {Γ y : ℝ} (hΓ : 0 < Γ) (hy : y ∈ ballisticSet Γ) :
    y ≤ (4 * Γ) ^ (-(1 : ℝ) / 3) := by
  rcases hy with ⟨hy_pos, k, hk0, _, heq⟩
  unfold ballisticEq at heq
  have hky : 0 < k + y := by linarith
  have h1yk : 0 < 1 + y / k := by positivity
  have hlog_ge : y / (k + y) ≤ Real.log (1 + y / k) := by
    have h1 := log_one_add_ge_div (div_nonneg hy_pos.le hk0.le)
    have h2 : (y / k) / (1 + y / k) = y / (k + y) := by field_simp
    linarith
  have hterm_ge : Γ * y ^ 3 / (k + y) ≤ Γ * y ^ 2 * Real.log (1 + y / k) := by
    have hm := mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ Γ * y ^ 2)
    have hr : Γ * y ^ 2 * (y / (k + y)) = Γ * y ^ 3 / (k + y) := by ring
    linarith
  have hdiv_le : Γ * y ^ 3 / (k + y) ≤ 1 - (k + y) := by linarith
  have hmul_le : Γ * y ^ 3 ≤ (1 - (k + y)) * (k + y) := (div_le_iff₀ hky).mp hdiv_le
  have hquad : (1 - (k + y)) * (k + y) ≤ 1 / 4 := by
    have hid : 1 / 4 - (1 - (k + y)) * (k + y) = (k + y - 1 / 2) ^ 2 := by ring
    have hsq : 0 ≤ (k + y - 1 / 2) ^ 2 := sq_nonneg (k + y - 1 / 2)
    linarith
  have hy3 : y ^ 3 ≤ (4 * Γ)⁻¹ := by
    have h4Γ : 0 < 4 * Γ := by positivity
    rw [inv_eq_one_div, le_div_iff₀ h4Γ]
    linarith
  have hrhs : ((4 * Γ) ^ (-(1 : ℝ) / 3)) ^ 3 = (4 * Γ)⁻¹ :=
    rpow_neg_third_cube (by positivity)
  rw [← hrhs] at hy3
  exact cube_strictMono.le_iff_le.mp hy3

private lemma ballisticY_le_rpow {Γ : ℝ} (hΓ : 0 < Γ) :
    ballisticY Γ ≤ (4 * Γ) ^ (-(1 : ℝ) / 3) :=
  csSup_le (ballisticSet_nonempty hΓ) (fun _ hy => ballistic_mem_le_rpow hΓ hy)

private lemma ballisticY_tendsto_zero : Tendsto ballisticY (𝓝[>] 0) (𝓝 1) := by
  have h_sqrt0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto Real.sqrt (𝓝 0) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt
    rw [Real.sqrt_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have h_lb_lim : Tendsto (fun Γ : ℝ => 1 - 2 * Real.sqrt Γ) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun Γ : ℝ => 1 - 2 * Real.sqrt Γ) (𝓝[>] 0) (𝓝 (1 - 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul h_sqrt0)
    simpa using h1
  have h_ev : ∀ᶠ Γ : ℝ in 𝓝[>] 0, 0 < Γ ∧ Γ < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with Γ h0 h1
    exact ⟨h0, h1⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lb_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [h_ev] with Γ ⟨hΓ0, hΓ1⟩
    let k : ℝ := Real.sqrt Γ
    have hk0 : 0 < k := Real.sqrt_pos.mpr hΓ0
    have hk1 : k < 1 := by
      have hlt := Real.sqrt_lt_sqrt hΓ0.le hΓ1
      rwa [Real.sqrt_one] at hlt
    rcases exists_ballisticEq hΓ0 hk0 hk1 with ⟨y, hy_pos, hy_le, heq⟩
    have hy_mem : y ∈ ballisticSet Γ := ⟨hy_pos, k, hk0, hk1, heq⟩
    have hy_sup : y ≤ ballisticY Γ := le_csSup (bddAbove_ballisticSet hΓ0) hy_mem
    unfold ballisticEq at heq
    have hy1 : y ≤ 1 := by linarith
    have hy3 : y ^ 3 ≤ 1 := by
      calc y ^ 3 ≤ 1 ^ 3 := cube_strictMono.monotone hy1
      _ = 1 := by norm_num
    have hlog : Real.log (1 + y / k) ≤ y / k := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + y / k)
      linarith
    have hterm1 : Γ * y ^ 2 * Real.log (1 + y / k) ≤ Γ * y ^ 2 * (y / k) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have hk_sq : k ^ 2 = Γ := Real.sq_sqrt hΓ0.le
    have hterm2 : Γ * y ^ 2 * (y / k) = k * y ^ 3 := by
      calc Γ * y ^ 2 * (y / k) = k ^ 2 * y ^ 2 * (y / k) := by rw [hk_sq]
      _ = k * y ^ 3 := by field_simp
    have hterm3 : k * y ^ 3 ≤ k := by
      have hm := mul_le_mul_of_nonneg_left hy3 hk0.le
      linarith
    have hy_lb : 1 - 2 * k ≤ y := by linarith
    exact hy_lb.trans hy_sup
  · filter_upwards [h_ev] with Γ ⟨hΓ0, _⟩
    exact ballisticY_le_one hΓ0

private lemma ballisticY_tendsto_atTop :
    Tendsto (fun Γ => ballisticY Γ / (2 * Γ) ^ (-(1 : ℝ) / 3)) atTop
      (𝓝 ((2 : ℝ) ^ (-(1 : ℝ) / 3))) := by
  let R : ℝ → ℝ := fun Γ => ballisticY Γ / (2 * Γ) ^ (-(1 : ℝ) / 3)
  have h_rpow_zero : Tendsto (fun Γ : ℝ => (4 * Γ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun Γ : ℝ => (4 : ℝ) ^ (-((1 : ℝ) / 3)) * Γ ^ (-((1 : ℝ) / 3)))
        atTop (𝓝 ((4 : ℝ) ^ (-((1 : ℝ) / 3)) * 0)) :=
      tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3))
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Γ hΓ
    have hexp : -(1 : ℝ) / 3 = -((1 : ℝ) / 3) := by ring
    rw [← hexp, ← Real.mul_rpow (by norm_num) hΓ.le]
  have h_lb_lim :
      Tendsto (fun Γ : ℝ => (1 / 2 : ℝ) - (4 * Γ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun Γ : ℝ => (1 / 2 : ℝ) - (4 * Γ) ^ (-(1 : ℝ) / 3))
        atTop (𝓝 ((1 / 2 : ℝ) - 0)) :=
      tendsto_const_nhds.sub h_rpow_zero
    simpa using h1
  have hR3_eq : ∀ {Γ : ℝ}, 0 < Γ → (R Γ) ^ 3 = 2 * Γ * (ballisticY Γ) ^ 3 := by
    intro Γ hΓ
    have h2Γ : 0 < 2 * Γ := by positivity
    have hc : ((2 * Γ) ^ (-(1 : ℝ) / 3)) ^ 3 = (2 * Γ)⁻¹ := rpow_neg_third_cube h2Γ
    calc (R Γ) ^ 3 = (ballisticY Γ) ^ 3 / ((2 * Γ) ^ (-(1 : ℝ) / 3)) ^ 3 := by
          dsimp only [R]; rw [div_pow]
    _ = (ballisticY Γ) ^ 3 / (2 * Γ)⁻¹ := by rw [hc]
    _ = 2 * Γ * (ballisticY Γ) ^ 3 := by field_simp
  have hR3_lim : Tendsto (fun Γ : ℝ => (R Γ) ^ 3) atTop (𝓝 (1 / 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lb_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Γ hΓ
      rcases exists_ballisticEq hΓ (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) with ⟨y, hy_pos, _, heq⟩
      have hy_mem : y ∈ ballisticSet Γ := ⟨hy_pos, 1 / 2, by norm_num, by norm_num, heq⟩
      have hy_sup : y ≤ ballisticY Γ := le_csSup (bddAbove_ballisticSet hΓ) hy_mem
      have hsup_ub : ballisticY Γ ≤ (4 * Γ) ^ (-(1 : ℝ) / 3) := ballisticY_le_rpow hΓ
      unfold ballisticEq at heq
      have hdiv2 : y / (1 / 2 : ℝ) = 2 * y := by ring
      rw [hdiv2] at heq
      have hlog : Real.log (1 + 2 * y) ≤ 2 * y := by
        have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * y)
        linarith
      have hterm : Γ * y ^ 2 * Real.log (1 + 2 * y) ≤ 2 * Γ * y ^ 3 := by
        have hm := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ Γ * y ^ 2)
        have hr : Γ * y ^ 2 * (2 * y) = 2 * Γ * y ^ 3 := by ring
        linarith
      have hy3_lb : 1 / 2 - y ≤ 2 * Γ * y ^ 3 := by linarith
      have hy3_mono : y ^ 3 ≤ (ballisticY Γ) ^ 3 := cube_strictMono.monotone hy_sup
      have h2Γ_mono : 2 * Γ * y ^ 3 ≤ 2 * Γ * (ballisticY Γ) ^ 3 :=
        mul_le_mul_of_nonneg_left hy3_mono (by positivity)
      rw [hR3_eq hΓ]
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Γ hΓ
      have hsup_ub : ballisticY Γ ≤ (4 * Γ) ^ (-(1 : ℝ) / 3) := ballisticY_le_rpow hΓ
      have hcube : (ballisticY Γ) ^ 3 ≤ ((4 * Γ) ^ (-(1 : ℝ) / 3)) ^ 3 :=
        cube_strictMono.monotone hsup_ub
      rw [rpow_neg_third_cube (by positivity)] at hcube
      have hmul : 2 * Γ * (ballisticY Γ) ^ 3 ≤ 2 * Γ * (4 * Γ)⁻¹ :=
        mul_le_mul_of_nonneg_left hcube (by positivity)
      have hr : 2 * Γ * (4 * Γ)⁻¹ = (1 / 2 : ℝ) := by field_simp; ring
      rw [hR3_eq hΓ]
      linarith
  have h_root :
      Tendsto (fun Γ : ℝ => ((R Γ) ^ 3) ^ ((1 : ℝ) / 3)) atTop
        (𝓝 ((1 / 2 : ℝ) ^ ((1 : ℝ) / 3))) :=
    hR3_lim.rpow_const (Or.inr (by norm_num))
  have h_lim_eq : (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ (-(1 : ℝ) / 3) := by
    have h1 : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    have h2 : -(1 : ℝ) / 3 = -((1 : ℝ) / 3) := by ring
    rw [h1, h2, Real.rpow_neg_eq_inv_rpow]
  rw [h_lim_eq] at h_root
  refine h_root.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Γ hΓ
  have hR_nonneg : 0 ≤ R Γ :=
    div_nonneg (ballisticY_pos hΓ).le (Real.rpow_pos_of_pos (by positivity) _).le
  rw [← Real.rpow_natCast (R Γ) 3, ← Real.rpow_mul hR_nonneg]
  have hexp : ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (1 : ℝ) := by norm_num
  rw [hexp, Real.rpow_one]

/-- **Theorem 1(5) & Appendix A.1 (Ballistic supremum bounds and `(2 Γ)^(-1/3)`-normalized limit):**
For the implicit-equation supremum `ballisticY Γ`:
1. For every `Γ > 0`, `0 < ballisticY Γ ≤ (4 Γ)^(-1/3)`.
2. As `Γ → 0+`, `ballisticY Γ → 1`.
3. As `Γ → ∞`, `ballisticY Γ / (2 Γ)^(-1/3) → 2^(-1/3)` (normalized by `(2 Γ)^(-1/3)` rather than `y_*`). -/
theorem thm_1_part5_ballistic_euler_asymptotics :
    (∀ Γ : ℝ, 0 < Γ → 0 < ballisticY Γ ∧ ballisticY Γ ≤ (4 * Γ) ^ (-(1 : ℝ) / 3)) ∧
    Tendsto ballisticY (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun Γ => ballisticY Γ / (2 * Γ) ^ (-(1 : ℝ) / 3)) atTop
      (𝓝 ((2 : ℝ) ^ (-(1 : ℝ) / 3))) :=
  ⟨fun _ hΓ => ⟨ballisticY_pos hΓ, ballisticY_le_rpow hΓ⟩,
    ballisticY_tendsto_zero, ballisticY_tendsto_atTop⟩

end AtmosphericEscape.Proofs

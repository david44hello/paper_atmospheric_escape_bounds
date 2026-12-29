-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AtmosphericEscape.Defs.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Concrete Non-Vacuous Witnesses and Fundamental 3D Identities

This module compiles concrete non-vacuous examples verifying that the core definitions in
`AtmosphericEscape.Defs.Basic` are non-degenerate and match ordinary 3D Euclidean calculus:
1. Coriolis zero-work identity `(Ω × u) · u = 0` for all `Ω, u ∈ ℝ³`.
2. Real cube root identity `(realCbrt x)^3 = x` for all `x : ℝ`.
3. Non-vacuous concrete checks for `S_dip`, `transcRHS`, `closureUpperBound`, and `escapeCone`.
4. Outward normal inner-product identity `⟨∇Φ, n̂⟩ = ‖∇Φ‖` whenever `∇Φ ≠ 0`.
-/

@[expose] public section

namespace AtmosphericEscape.Examples

open MeasureTheory

/-- Coriolis force performs identically zero mechanical work: `(Ω × u) · u = 0` for all `Ω, u ∈ ℝ³`. -/
theorem coriolis_zero_work (Ω u : Point3) : inner ℝ (cross3 Ω u) u = 0 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, cross3, RCLike.inner_apply, conj_trivial]
  change u 0 * (Ω 1 * u 2 - Ω 2 * u 1) + u 1 * (Ω 2 * u 0 - Ω 0 * u 2) +
    u 2 * (Ω 0 * u 1 - Ω 1 * u 0) = 0
  ring

/-- Outward unit normal satisfies `⟨∇Φ, n̂⟩ = ‖∇Φ‖` at every regular point (`∇Φ ≠ 0`). -/
theorem inner_grad_outwardNormal {Φ : Point3 → ℝ} {x : Point3} (h : grad3 Φ x ≠ 0) :
    inner ℝ (grad3 Φ x) (outwardNormal Φ x) = ‖grad3 Φ x‖ := by
  unfold outwardNormal
  rw [inner_smul_right, real_inner_self_eq_norm_sq]
  have hpos : ‖grad3 Φ x‖ ≠ 0 := norm_ne_zero_iff.mpr h
  field_simp [hpos]

/-- Outward unit normal has norm `1` at every regular point (`∇Φ ≠ 0`). -/
theorem norm_outwardNormal {Φ : Point3 → ℝ} {x : Point3} (h : grad3 Φ x ≠ 0) :
    ‖outwardNormal Φ x‖ = 1 := by
  unfold outwardNormal
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)

/-- `realCbrt` is the exact real cube root: `(realCbrt x)^3 = x` for every `x : ℝ`. -/
theorem realCbrt_pow_three (x : ℝ) : (realCbrt x) ^ 3 = x := by
  unfold realCbrt
  split_ifs with h
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h]
    norm_num
  · have hneg : 0 ≤ -x := by linarith
    have : (-((-x) ^ ((1 : ℝ) / 3))) ^ 3 = -(((-x) ^ ((1 : ℝ) / 3)) ^ 3) := by ring
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul hneg]
    norm_num

/-- Non-vacuous dipole check at `ξ = 1`: `S_dip 1 = 1`. -/
theorem S_dip_at_one : S_dip 1 = 1 := by
  unfold S_dip Real.arcosh
  norm_num

/-- Non-vacuous escape-cone membership: `v_esc • n̂` lies in `escapeCone n̂ v_esc` for unit `n̂` and `v_esc > 0`. -/
theorem mem_escapeCone_radial {n_hat : Point3} {v_esc : ℝ}
    (hn : ‖n_hat‖ = 1) (hv : 0 < v_esc) :
    (v_esc • n_hat) ∈ escapeCone n_hat v_esc := by
  constructor
  · rw [inner_smul_left, real_inner_self_eq_norm_sq, hn]
    simp [hv]
  · rw [norm_smul, Real.norm_of_nonneg hv.le, hn, mul_one]

/-- Non-vacuous `transcRHS` check: at `Γ = 1, y = 1`, `transcRHS 1 1 = log 2 > 0`. -/
theorem transcRHS_one_one : transcRHS 1 1 = Real.log 2 := by
  unfold transcRHS
  norm_num

/-- Non-vacuous closure bound check: for `F_XUV = 1, β_opt = 0, A_* = 1, E₀⁺ = 0`, `closureUpperBound = 1`. -/
theorem closureUpperBound_trivial_check : closureUpperBound 1 0 1 0 = 1 := by
  unfold closureUpperBound
  norm_num

end AtmosphericEscape.Examples

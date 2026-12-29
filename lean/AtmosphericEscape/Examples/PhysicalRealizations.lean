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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic and 1D Radial Realizations

Proves concrete 3D centrifugal and 1D radial/profile identities directly from Mathlib:
1. `centrifugal_laplacian`: Centrifugal term in the derivation of Eq. (2.2),
   `Δ(-½ ‖Ω × r‖²) = -2 ‖Ω‖²` in `ℝ³` (does not prove the full potential Poisson equation).
2. `cold_ballistic_euler_realization`: 1D spherical cold ballistic Euler radial mass-flux
   identity (`4π r² ρ u = Mdot`), radial momentum derivative (`HasDerivAt u`), and finite-shell
   `[R₀, R_L]` cooling integral (Appendix A.1; omits the 3D PDE, the energy equation involving
   `Q_abs` in Eq. (A.5), and the improper `[R₀, ∞)` integral in Eq. (A.6)).
3. `variational_ode_attainment`: Conditional inverse-profile integral and derivative identities
   for the reduced-class variational ODE given `Mdot, E_in, ΔΦ, b > 0` and the scalar selection
   equality `heq` (`b` is not tied to `Λ₀` and no attaining 3D flow is constructed; Theorem 1(5)).
-/

@[expose] public section

namespace AtmosphericEscape.Examples

open MeasureTheory Filter Topology

/-- Helper: coordinate representation of `‖cross3 Ω r‖²` in `ℝ³`. -/
theorem norm_sq_cross3 (Ω r : Point3) :
    ‖cross3 Ω r‖ ^ 2 =
      (Ω 1 * r 2 - Ω 2 * r 1) ^ 2 +
      (Ω 2 * r 0 - Ω 0 * r 2) ^ 2 +
      (Ω 0 * r 1 - Ω 1 * r 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, cross3, Real.norm_eq_abs, sq_abs]
  rfl

/-- Centrifugal term in the derivation of Eq. (2.2): `Φ_cent(r) = -½ ‖Ω × r‖²` satisfies
`ΔΦ_cent(r) = -2 ‖Ω‖²` everywhere in `ℝ³`. -/
theorem centrifugal_laplacian (Ω x : Point3) :
    laplacian3 (fun r : Point3 => -(1 / 2 : ℝ) * ‖cross3 Ω r‖ ^ 2) x = -2 * ‖Ω‖ ^ 2 := by
  let p0 : Point3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p1 : Point3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p2 : Point3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hΦ : (fun r : Point3 => -(1 / 2 : ℝ) * ‖cross3 Ω r‖ ^ 2) =
      fun r : Point3 =>
        -(1 / 2 : ℝ) * ((Ω 1 * p2 r - Ω 2 * p1 r) ^ 2 +
          (Ω 2 * p0 r - Ω 0 * p2 r) ^ 2 + (Ω 0 * p1 r - Ω 1 * p0 r) ^ 2) := by
    ext r; rw [norm_sq_cross3]; rfl
  rw [hΦ]
  have hderiv1 : ∀ (y : Point3),
      HasFDerivAt (fun r : Point3 =>
        -(1 / 2 : ℝ) * ((Ω 1 * p2 r - Ω 2 * p1 r) ^ 2 +
          (Ω 2 * p0 r - Ω 0 * p2 r) ^ 2 + (Ω 0 * p1 r - Ω 1 * p0 r) ^ 2))
        ((-(1 / 2 : ℝ)) •
          ((2 * (Ω 1 * p2 y - Ω 2 * p1 y)) • (Ω 1 • p2 - Ω 2 • p1) +
           (2 * (Ω 2 * p0 y - Ω 0 * p2 y)) • (Ω 2 • p0 - Ω 0 • p2) +
           (2 * (Ω 0 * p1 y - Ω 1 * p0 y)) • (Ω 0 • p1 - Ω 1 • p0))) y := by
    intro y
    have t1 := ((p2.hasFDerivAt (x := y) |>.const_mul (Ω 1)).sub
      (p1.hasFDerivAt (x := y) |>.const_mul (Ω 2))).pow 2
    have t2 := ((p0.hasFDerivAt (x := y) |>.const_mul (Ω 2)).sub
      (p2.hasFDerivAt (x := y) |>.const_mul (Ω 0))).pow 2
    have t3 := ((p1.hasFDerivAt (x := y) |>.const_mul (Ω 0)).sub
      (p0.hasFDerivAt (x := y) |>.const_mul (Ω 1))).pow 2
    have tall := ((t1.add t2).add t3).const_mul (-(1 / 2 : ℝ))
    convert tall using 1
    ext v
    simp [smul_eq_mul]
  have hp1 : ∀ (i : Fin 3),
      partial3 i (fun r : Point3 =>
        -(1 / 2 : ℝ) * ((Ω 1 * p2 r - Ω 2 * p1 r) ^ 2 +
          (Ω 2 * p0 r - Ω 0 * p2 r) ^ 2 + (Ω 0 * p1 r - Ω 1 * p0 r) ^ 2)) =
      fun y : Point3 =>
        -((Ω 1 * p2 y - Ω 2 * p1 y) * (Ω 1 * p2 (e3 i) - Ω 2 * p1 (e3 i)) +
          (Ω 2 * p0 y - Ω 0 * p2 y) * (Ω 2 * p0 (e3 i) - Ω 0 * p2 (e3 i)) +
          (Ω 0 * p1 y - Ω 1 * p0 y) * (Ω 0 * p1 (e3 i) - Ω 1 * p0 (e3 i))) := by
    intro i
    ext y
    unfold partial3
    rw [(hderiv1 y).fderiv]
    simp [smul_eq_mul]
    ring
  have hp2 : ∀ (i : Fin 3),
      partial3 i (partial3 i (fun r : Point3 =>
        -(1 / 2 : ℝ) * ((Ω 1 * p2 r - Ω 2 * p1 r) ^ 2 +
          (Ω 2 * p0 r - Ω 0 * p2 r) ^ 2 + (Ω 0 * p1 r - Ω 1 * p0 r) ^ 2))) x =
      -((Ω 1 * p2 (e3 i) - Ω 2 * p1 (e3 i)) ^ 2 +
        (Ω 2 * p0 (e3 i) - Ω 0 * p2 (e3 i)) ^ 2 +
        (Ω 0 * p1 (e3 i) - Ω 1 * p0 (e3 i)) ^ 2) := by
    intro i
    rw [hp1 i]
    set c1 := Ω 1 * p2 (e3 i) - Ω 2 * p1 (e3 i)
    set c2 := Ω 2 * p0 (e3 i) - Ω 0 * p2 (e3 i)
    set c3 := Ω 0 * p1 (e3 i) - Ω 1 * p0 (e3 i)
    let L : Point3 →L[ℝ] ℝ :=
      -(c1 • (Ω 1 • p2 - Ω 2 • p1) + c2 • (Ω 2 • p0 - Ω 0 • p2) + c3 • (Ω 0 • p1 - Ω 1 • p0))
    have hL : (fun y : Point3 =>
        -((Ω 1 * p2 y - Ω 2 * p1 y) * c1 +
          (Ω 2 * p0 y - Ω 0 * p2 y) * c2 +
          (Ω 0 * p1 y - Ω 1 * p0 y) * c3)) = (L : Point3 → ℝ) := by
      ext y; simp [L, smul_eq_mul]; ring
    unfold partial3
    rw [hL, L.fderiv]
    simp [L, c1, c2, c3, smul_eq_mul]
    ring
  unfold laplacian3
  rw [Fin.sum_univ_three, hp2 0, hp2 1, hp2 2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have he : p0 (e3 0) = 1 ∧ p1 (e3 0) = 0 ∧ p2 (e3 0) = 0 ∧
            p0 (e3 1) = 0 ∧ p1 (e3 1) = 1 ∧ p2 (e3 1) = 0 ∧
            p0 (e3 2) = 0 ∧ p1 (e3 2) = 0 ∧ p2 (e3 2) = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [p0, p1, p2, e3, EuclideanSpace.proj]
  rcases he with ⟨h00, h10, h20, h01, h11, h21, h02, h12, h22⟩
  rw [h00, h10, h20, h01, h11, h21, h02, h12, h22]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- **1D spherical cold ballistic Euler radial mass-flux and momentum identities and finite-shell
`[R₀, R_L]` cooling integral (Appendix A.1):**
For `G, M_p, R₀, Mdot, Λ₀, u_inf > 0` and `R₀ < R_L`, the radial profiles
`u(r) = √(u_inf² + 2 G M_p / r)` and `ρ(r) = Mdot / (4π r² u(r))` satisfy the radial mass-flux
identity `4π r² ρ(r) u(r) = Mdot`, the radial momentum derivative
`HasDerivAt u (-(G M_p) / (r² u(r))) r`, and the finite-shell `[R₀, R_L]` radiative cooling integral
`∫_{R₀}^{R_L} 4π r² Λ₀ ρ(r)² dr = (Λ₀ Mdot² / (8π G M_p)) ln((K_inf + Mdot G M_p/R₀) / (K_inf + Mdot G M_p/R_L))`
where `K_inf = ½ Mdot u_inf²` (omits the 3D PDE, Eq. (A.5) energy equation, and `[R₀, ∞)` integral). -/
theorem cold_ballistic_euler_realization
    {G M_p R₀ R_L Mdot Λ₀ u_inf : ℝ}
    (hG : 0 < G) (hMp : 0 < M_p) (hR₀ : 0 < R₀) (hR : R₀ < R_L)
    (hMdot : 0 < Mdot) (hΛ₀ : 0 < Λ₀) (hu : 0 < u_inf) :
    let u : ℝ → ℝ := fun r => Real.sqrt (u_inf ^ 2 + 2 * G * M_p / r)
    let ρ : ℝ → ℝ := fun r => Mdot / (4 * Real.pi * r ^ 2 * u r)
    let K_inf := (1 / 2 : ℝ) * Mdot * u_inf ^ 2
    (∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * u r = Mdot) ∧
    (∀ r > 0, HasDerivAt u (-(G * M_p) / (r ^ 2 * u r)) r) ∧
    (∫ r in R₀..R_L, 4 * Real.pi * r ^ 2 * Λ₀ * (ρ r) ^ 2) =
      (Λ₀ * Mdot ^ 2 / (8 * Real.pi * G * M_p)) *
        Real.log ((K_inf + Mdot * (G * M_p / R₀)) / (K_inf + Mdot * (G * M_p / R_L))) := by
  intro u ρ K_inf
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hu_pos : ∀ r > 0, 0 < u r := fun r hr =>
    Real.sqrt_pos.mpr (by positivity)
  have hmass : ∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * u r = Mdot := by
    intro r hr
    have hu' : u r ≠ 0 := (hu_pos r hr).ne'
    have hden : 4 * Real.pi * r ^ 2 * u r ≠ 0 := by positivity
    simp only [ρ]
    field_simp [hden]
  have hmom : ∀ r > 0, HasDerivAt u (-(G * M_p) / (r ^ 2 * u r)) r := by
    intro r hr
    have harg : HasDerivAt (fun t => u_inf ^ 2 + 2 * G * M_p / t) (-(2 * G * M_p) / r ^ 2) r := by
      have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr.ne'
      have h2 := (h1.const_mul (2 * G * M_p)).const_add (u_inf ^ 2)
      convert h2 using 1
      · ext t; ring
      · ring
    have hpos : u_inf ^ 2 + 2 * G * M_p / r ≠ 0 := by positivity
    have hsq := harg.sqrt hpos
    convert hsq using 1
    have hu' : u r ≠ 0 := (hu_pos r hr).ne'
    simp only [u]
    field_simp [hu', hr.ne']
  refine ⟨hmass, hmom, ?_⟩
  let F : ℝ → ℝ := fun r =>
    -(Λ₀ * Mdot ^ 2 / (8 * Real.pi * G * M_p)) * Real.log (u_inf ^ 2 + 2 * G * M_p / r)
  have hF_deriv : ∀ r ∈ Set.uIcc R₀ R_L,
      HasDerivAt F (4 * Real.pi * r ^ 2 * Λ₀ * (ρ r) ^ 2) r := by
    intro r hr
    rw [Set.uIcc_of_le hR.le] at hr
    have hrpos : 0 < r := lt_of_lt_of_le hR₀ hr.1
    have harg_pos : 0 < u_inf ^ 2 + 2 * G * M_p / r := by positivity
    have harg : HasDerivAt (fun t => u_inf ^ 2 + 2 * G * M_p / t) (-(2 * G * M_p) / r ^ 2) r := by
      have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hrpos.ne'
      have h2 := (h1.const_mul (2 * G * M_p)).const_add (u_inf ^ 2)
      convert h2 using 1
      · ext t; ring
      · ring
    have hlog := (harg.log harg_pos.ne').const_mul (-(Λ₀ * Mdot ^ 2 / (8 * Real.pi * G * M_p)))
    convert hlog using 1
    have hsq : (u r) ^ 2 = u_inf ^ 2 + 2 * G * M_p / r := Real.sq_sqrt harg_pos.le
    simp only [ρ]
    rw [div_pow, mul_pow, mul_pow, hsq]
    field_simp [hpi.ne', hG.ne', hMp.ne', hrpos.ne', harg_pos.ne']
    ring
  have hcont : ContinuousOn (fun r => 4 * Real.pi * r ^ 2 * Λ₀ * (ρ r) ^ 2) (Set.uIcc R₀ R_L) := by
    rw [Set.uIcc_of_le hR.le]
    intro r hr
    have hrpos : 0 < r := lt_of_lt_of_le hR₀ hr.1
    have hu_cont : ContinuousAt u r :=
      (continuousAt_const.add (continuousAt_const.div continuousAt_id hrpos.ne')).sqrt
    have hden_ne : 4 * Real.pi * r ^ 2 * u r ≠ 0 := by
      have := hu_pos r hrpos; positivity
    have hρ_cont : ContinuousAt ρ r :=
      continuousAt_const.div
        (((continuousAt_const.mul (continuousAt_id.pow 2)).mul hu_cont)) hden_ne
    exact ((continuousAt_const.mul (continuousAt_id.pow 2)).mul continuousAt_const |>.mul
      (hρ_cont.pow 2)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont.intervalIntegrable]
  have hp0 : 0 < u_inf ^ 2 + 2 * G * M_p / R₀ := by positivity
  have hpL : 0 < u_inf ^ 2 + 2 * G * M_p / R_L := by
    have : 0 < R_L := lt_trans hR₀ hR
    positivity
  have hratio : (K_inf + Mdot * (G * M_p / R₀)) / (K_inf + Mdot * (G * M_p / R_L)) =
      (u_inf ^ 2 + 2 * G * M_p / R₀) / (u_inf ^ 2 + 2 * G * M_p / R_L) := by
    simp only [K_inf]
    field_simp [hMdot.ne', hpL.ne']
  rw [hratio, Real.log_div hp0.ne' hpL.ne']
  simp only [F]
  ring

/-- **Conditional reduced-class variational ODE inverse-profile identities (Theorem 1(5)):**
Given `Mdot, E_in, ΔΦ, b > 0` and the scalar selection equality
`heq : 1 - Mdot ΔΦ / E_in = (b / (Mdot E_in)) ln(1 + Mdot E_in / b)`,
the inverse potential profile `Ψ(E) := ∫_0^E t / (Mdot * t + b) dt` satisfies `Ψ(0) = 0`,
`Ψ(E_in) = ΔΦ`, and `Ψ'(E) = E / (Mdot * E + b)` (`b` is not tied to `Λ₀` and no 3D flow is constructed). -/
theorem variational_ode_attainment
    {Mdot E_in ΔΦ b : ℝ}
    (hMdot : 0 < Mdot) (hEin : 0 < E_in) (_hΔΦ : 0 < ΔΦ) (hb : 0 < b)
    (heq : 1 - Mdot * ΔΦ / E_in = (b / (Mdot * E_in)) * Real.log (1 + Mdot * E_in / b)) :
    (∫ t in (0 : ℝ)..0, t / (Mdot * t + b)) = 0 ∧
    (∫ t in (0 : ℝ)..E_in, t / (Mdot * t + b)) = ΔΦ ∧
    (∀ E ≥ 0, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, t / (Mdot * t + b))
      (E / (Mdot * E + b)) E) := by
  let F : ℝ → ℝ := fun x => x / Mdot - (b / Mdot ^ 2) * Real.log (Mdot * x + b)
  have hF_deriv : ∀ E : ℝ, 0 < Mdot * E + b →
      HasDerivAt F (E / (Mdot * E + b)) E := by
    intro E hden
    have h1 : HasDerivAt (fun x => x / Mdot) (1 / Mdot) E := (hasDerivAt_id E).div_const Mdot
    have h2 : HasDerivAt (fun x => Mdot * x + b) Mdot E := by
      simpa using ((hasDerivAt_id E).const_mul Mdot).add_const b
    have h3 := (h2.log hden.ne').const_mul (b / Mdot ^ 2)
    convert h1.sub h3 using 1
    field_simp [hMdot.ne', hden.ne']
    have hden' : E * Mdot + b ≠ 0 := by linarith
    field_simp [hden']
    ring
  have hcont : ∀ x ≥ (0 : ℝ), ContinuousOn (fun t => t / (Mdot * t + b)) (Set.uIcc 0 x) := by
    intro x hx
    rw [Set.uIcc_of_le hx]
    intro t ht
    have hden : Mdot * t + b ≠ 0 := by have := ht.1; positivity
    exact (continuousAt_id.div ((continuousAt_const.mul continuousAt_id).add continuousAt_const)
      hden).continuousWithinAt
  refine ⟨by simp, ?_, ?_⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hF_deriv t (by rw [Set.uIcc_of_le hEin.le] at ht; have := ht.1; positivity))
      (hcont E_in hEin.le).intervalIntegrable]
    have hpos1 : 0 < Mdot * E_in + b := by positivity
    have hlog : Real.log (Mdot * E_in + b) - Real.log b = Real.log (1 + Mdot * E_in / b) := by
      rw [← Real.log_div hpos1.ne' hb.ne']
      congr 1
      field_simp [hb.ne']
      ring
    have hstep : F E_in - F 0 =
        (E_in / Mdot) * (1 - (b / (Mdot * E_in)) * Real.log (1 + Mdot * E_in / b)) := by
      simp only [F, mul_zero, zero_add, zero_div]
      calc E_in / Mdot - b / Mdot ^ 2 * Real.log (Mdot * E_in + b) -
            (0 - b / Mdot ^ 2 * Real.log b)
          = E_in / Mdot - (b / Mdot ^ 2) * (Real.log (Mdot * E_in + b) - Real.log b) := by ring
        _ = E_in / Mdot - (b / Mdot ^ 2) * Real.log (1 + Mdot * E_in / b) := by rw [hlog]
        _ = (E_in / Mdot) * (1 - (b / (Mdot * E_in)) * Real.log (1 + Mdot * E_in / b)) := by
            field_simp [hMdot.ne', hEin.ne']
    rw [hstep, ← heq]
    field_simp [hMdot.ne', hEin.ne']
    ring
  · intro E hE
    have hdenE : 0 < Mdot * E + b := by positivity
    have hcontE : ContinuousAt (fun t => t / (Mdot * t + b)) E :=
      continuousAt_id.div ((continuousAt_const.mul continuousAt_id).add continuousAt_const) hdenE.ne'
    have hsm : StronglyMeasurableAtFilter (fun t => t / (Mdot * t + b)) (𝓝 E) volume :=
      (measurable_id.div
        ((measurable_const.mul measurable_id).add measurable_const)).stronglyMeasurable.stronglyMeasurableAtFilter
    exact intervalIntegral.integral_hasDerivAt_right
      (hcont E hE).intervalIntegrable hsm hcontE

end AtmosphericEscape.Examples

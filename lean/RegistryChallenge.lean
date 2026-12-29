-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Registry Challenge Statements: Radiative Cooling Caps Atmospheric Outflow (v1)

Self-contained Mathlib-only definitions (identical in order and body to
`AtmosphericEscape/Defs/Basic.lean`) and all 31 compared theorem statements exported by
`AtmosphericEscape/Paper/Statements.lean`.
-/

@[expose] public section

namespace AtmosphericEscape

open MeasureTheory Filter Topology

/-! ### 1. Ambient Euclidean space and differential operators -/

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Point3 := EuclideanSpace ℝ (Fin 3)

/-- Standard basis vector `e_i` in `ℝ³`. -/
noncomputable def e3 (i : Fin 3) : Point3 :=
  EuclideanSpace.single i (1 : ℝ)

/-- Partial derivative `∂_i f(x)` along the `i`-th coordinate axis in `ℝ³`. -/
noncomputable def partial3 (i : Fin 3) (f : Point3 → ℝ) (x : Point3) : ℝ :=
  fderiv ℝ f x (e3 i)

/-- Euclidean gradient `∇f(x) ∈ ℝ³`. -/
noncomputable def grad3 (f : Point3 → ℝ) (x : Point3) : Point3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => partial3 i f x)

/-- Euclidean Laplacian `Δf(x) = ∑_i ∂_i² f(x)` in `ℝ³`. -/
noncomputable def laplacian3 (f : Point3 → ℝ) (x : Point3) : ℝ :=
  ∑ i : Fin 3, partial3 i (partial3 i f) x

/-- Euclidean divergence `∇·F(x) = ∑_i ∂_i F_i(x)` in `ℝ³`. -/
noncomputable def div3 (F : Point3 → Point3) (x : Point3) : ℝ :=
  ∑ i : Fin 3, partial3 i (fun y => F y i) x

/-- Standard 3D cross product `a × b` in `ℝ³`. -/
noncomputable def cross3 (a b : Point3) : Point3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![
    a 1 * b 2 - a 2 * b 1,
    a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

/-- Outward unit normal `n̂ = ∇Φ_eff / ‖∇Φ_eff‖` (equals `0` at critical points where `∇Φ_eff = 0`). -/
noncomputable def outwardNormal (Φ_eff : Point3 → ℝ) (x : Point3) : Point3 :=
  (‖grad3 Φ_eff x‖)⁻¹ • grad3 Φ_eff x

/-! ### 2. Analytic functions and exact closed forms (Theorems 1–5 & Appendices A.1–A.2) -/

/-- Real cube root on `ℝ`, preserving sign for negative arguments. -/
noncomputable def realCbrt (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3))

/-- Right-hand side `g(Γ y²) = Γ y² ln(1 + 1/(Γ y²))` of Theorem 1(1), extended continuously by `0` at `y = 0` or `Γ = 0`. -/
noncomputable def transcRHS (Γ y : ℝ) : ℝ :=
  if Γ * y ^ 2 = 0 then 0 else Γ * y ^ 2 * Real.log (1 + 1 / (Γ * y ^ 2))

/-- Explicit Cardano real root `y_cub(Γ)` of `y + 2 Γ y³ = 1` for `Γ > 0` (Appendix A.1, Eq. (A.1)). -/
noncomputable def cardanoRoot (Γ : ℝ) : ℝ :=
  realCbrt (1 / (4 * Γ) + Real.sqrt (1 / (16 * Γ ^ 2) + 1 / (216 * Γ ^ 3))) +
  realCbrt (1 / (4 * Γ) - Real.sqrt (1 / (16 * Γ ^ 2) + 1 / (216 * Γ ^ 3)))

/-- Cold ballistic Euler implicit equation `y + k + Γ y² ln(1 + y/k) = 1` (Appendix A.1). -/
def ballisticEq (Γ k y : ℝ) : Prop :=
  y + k + Γ * y ^ 2 * Real.log (1 + y / k) = 1

/-- Optimal unforced cold ballistic Euler efficiency `y_bal(Γ) = sup_{k ∈ (0,1)} y(k)` (Theorem 1(5), Appendix A.1). -/
noncomputable def ballisticY (Γ : ℝ) : ℝ :=
  sSup {y : ℝ | 0 < y ∧ ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ballisticEq Γ k y}

/-! ### 3. Nested 3D Roche equipotential shell (finite-volume interface) -/

/-- Abstract finite-volume 3D rotating Roche equipotential shell interface `𝒟 ⊂ {Φ₀ < Φ_eff < Φ_L}`
with parameters `G, M_p > 0`, `Ω ≥ 0`, `Φ₀ < Φ_L`, and `ΔΦ_eff = -2 Ω²` in `𝒟`. -/
structure RocheShell where
  G : ℝ
  M_p : ℝ
  Ω : ℝ
  Φ₀ : ℝ
  Φ_L : ℝ
  hG : 0 < G
  hMp : 0 < M_p
  hΩ : 0 ≤ Ω
  hΦ : Φ₀ < Φ_L
  dom : Set Point3
  isOpen_dom : IsOpen dom
  Φ_eff : Point3 → ℝ
  Φ_bounds : ∀ x ∈ dom, Φ₀ < Φ_eff x ∧ Φ_eff x < Φ_L
  contDiff_Φ : ContDiffOn ℝ 2 Φ_eff dom
  continuousOn_grad_Φ : ContinuousOn (grad3 Φ_eff) (closure dom)
  laplacian_Φ : ∀ x ∈ dom, laplacian3 Φ_eff x = -2 * Ω ^ 2
  surf : ℝ → Set Point3
  σ : ℝ → Measure Point3
  measurableSet_surf : ∀ φ ∈ Set.Icc Φ₀ Φ_L, MeasurableSet (surf φ)
  Φ_on_surf : ∀ φ ∈ Set.Icc Φ₀ Φ_L, ∀ x ∈ surf φ, Φ_eff x = φ
  surf_sub_closure : ∀ φ ∈ Set.Icc Φ₀ Φ_L, surf φ ⊆ closure dom
  surf_interior_sub : ∀ φ ∈ Set.Ioo Φ₀ Φ_L, surf φ ⊆ dom
  integrableOn_grad_Φ : ∀ φ ∈ Set.Icc Φ₀ Φ_L,
    IntegrableOn (fun x => ‖grad3 Φ_eff x‖) (surf φ) (σ φ)
  V_int : ℝ → ℝ
  V_int_nonneg : ∀ φ ∈ Set.Icc Φ₀ Φ_L, 0 ≤ V_int φ
  volume_band_ne_top : ∀ {φ₁ φ₂ : ℝ}, Φ₀ ≤ φ₁ → φ₁ ≤ φ₂ → φ₂ ≤ Φ_L →
    volume {x ∈ dom | φ₁ < Φ_eff x ∧ Φ_eff x < φ₂} ≠ ⊤
  V_int_diff : ∀ {φ₁ φ₂ : ℝ}, Φ₀ ≤ φ₁ → φ₁ ≤ φ₂ → φ₂ ≤ Φ_L →
    V_int φ₂ - V_int φ₁ = (volume {x ∈ dom | φ₁ < Φ_eff x ∧ Φ_eff x < φ₂}).toReal
  ae_regular :
    ∀ᵐ φ ∂(volume.restrict (Set.Ioo Φ₀ Φ_L)),
      ∀ᵐ x ∂((σ φ).restrict (surf φ)), grad3 Φ_eff x ≠ 0
  ae_regular_endpoints :
    (∀ᵐ x ∂((σ Φ₀).restrict (surf Φ₀)), grad3 Φ_eff x ≠ 0) ∧
    (∀ᵐ x ∂((σ Φ_L).restrict (surf Φ_L)), grad3 Φ_eff x ≠ 0)
  gauss_law_base :
    ∫ x in surf Φ₀, inner ℝ (grad3 Φ_eff x) (outwardNormal Φ_eff x) ∂(σ Φ₀) =
      4 * Real.pi * G * M_p - 2 * Ω ^ 2 * V_int Φ₀
  gauss_green_band :
    ∀ {φ₁ φ₂ : ℝ}, Φ₀ ≤ φ₁ → φ₁ < φ₂ → φ₂ ≤ Φ_L →
    ∀ F : Point3 → Point3,
      ContDiffOn ℝ 1 F {x ∈ dom | φ₁ < Φ_eff x ∧ Φ_eff x < φ₂} →
      ContinuousOn F (closure {x ∈ dom | φ₁ < Φ_eff x ∧ Φ_eff x < φ₂}) →
      IntegrableOn (div3 F) {x ∈ dom | φ₁ < Φ_eff x ∧ Φ_eff x < φ₂} volume →
      IntegrableOn (fun x => inner ℝ (F x) (outwardNormal Φ_eff x)) (surf φ₁) (σ φ₁) →
      IntegrableOn (fun x => inner ℝ (F x) (outwardNormal Φ_eff x)) (surf φ₂) (σ φ₂) →
      ∫ x in {x ∈ dom | φ₁ < Φ_eff x ∧ Φ_eff x < φ₂}, div3 F x =
        (∫ x in surf φ₂, inner ℝ (F x) (outwardNormal Φ_eff x) ∂(σ φ₂)) -
        (∫ x in surf φ₁, inner ℝ (F x) (outwardNormal Φ_eff x) ∂(σ φ₁))
  ae_grad_ne_zero : ∀ᵐ x ∂(volume.restrict dom), grad3 Φ_eff x ≠ 0
  coarea_weighted :
    ∀ {φ₁ φ₂ : ℝ}, Φ₀ ≤ φ₁ → φ₁ ≤ φ₂ → φ₂ ≤ Φ_L →
    ∀ g : Point3 → ℝ,
      IntegrableOn (fun x => g x * ‖grad3 Φ_eff x‖) {x ∈ dom | φ₁ < Φ_eff x ∧ Φ_eff x < φ₂} volume →
      (∀ᵐ φ ∂(volume.restrict (Set.Ioo φ₁ φ₂)),
        IntegrableOn g (surf φ) (σ φ)) ∧
      IntervalIntegrable (fun φ => ∫ x in surf φ, g x ∂(σ φ)) volume φ₁ φ₂ ∧
      ∫ x in {x ∈ dom | φ₁ < Φ_eff x ∧ Φ_eff x < φ₂}, g x * ‖grad3 Φ_eff x‖ =
        ∫ φ in φ₁..φ₂, ∫ x in surf φ, g x ∂(σ φ)

namespace RocheShell

/-- Potential drop `ΔΦ = Φ_L - Φ₀ > 0`. -/
def dPhi (S : RocheShell) : ℝ := S.Φ_L - S.Φ₀

/-- Equipotential subshell `𝒟_{φ₁,φ₂} = {x ∈ 𝒟 : φ₁ < Φ_eff(x) < φ₂}`. -/
def domBand (S : RocheShell) (φ₁ φ₂ : ℝ) : Set Point3 :=
  {x ∈ S.dom | φ₁ < S.Φ_eff x ∧ S.Φ_eff x < φ₂}

/-- Gravitational flux `G_grav(φ) = ∮_{Σ_φ} |∇Φ_eff| dS` (Eq. (4)). -/
noncomputable def G_grav (S : RocheShell) (φ : ℝ) : ℝ :=
  ∫ x in S.surf φ, ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)

/-- Maximum gravitational flux `G_max = 4π G M_p - 2 Ω² V_int(Φ₀)` (Eq. (5)). -/
noncomputable def G_max (S : RocheShell) : ℝ :=
  4 * Real.pi * S.G * S.M_p - 2 * S.Ω ^ 2 * S.V_int S.Φ₀

/-- Exact potential-drop tidal reduction factor `K_tide = ΔΦ / (G M_p / R₀)` (Theorem 1(3)). -/
noncomputable def K_tide (S : RocheShell) (R₀ : ℝ) : ℝ :=
  S.dPhi / (S.G * S.M_p / R₀)

/-- Rotating variable-geometry factor `S_rot = (4π G M_p / ΔΦ) ∫_{Φ₀}^{Φ_L} (4π G M_p - 2 Ω² V_int(φ))⁻¹ dφ` (Theorem 1(4), Corollary 1). -/
noncomputable def S_rot (S : RocheShell) : ℝ :=
  (4 * Real.pi * S.G * S.M_p / S.dPhi) *
    ∫ φ in S.Φ₀..S.Φ_L, (4 * Real.pi * S.G * S.M_p - 2 * S.Ω ^ 2 * S.V_int φ)⁻¹

end RocheShell

/-! ### 4. Steady 3D compressible radiative-hydrodynamic / MHD outflow -/

/-- Steady 3D compressible radiative-hydrodynamic or MHD flow on a `RocheShell` satisfying
steady mass conservation `∇·(ρ u) = 0` and total-energy balance `∇·J_E = Q_abs - Λ_cool`
with separately integrable heating and cooling `Q_abs, Λ_cool ∈ L¹(𝒟)` (Section 2.2, Eqs. (7)–(8)). -/
structure SteadyFlow (S : RocheShell) where
  ρ : Point3 → ℝ
  u : Point3 → Point3
  h : Point3 → ℝ
  q_nonadv : Point3 → Point3
  Q_abs : Point3 → ℝ
  Λ_cool : Point3 → ℝ
  hρ_pos : ∀ x, 0 < ρ x
  hρ_meas : Measurable ρ
  hh_nonneg : ∀ x, 0 ≤ h x
  hQ_nonneg : ∀ x, 0 ≤ Q_abs x
  hΛ_nonneg : ∀ x, 0 ≤ Λ_cool x
  hQ_int : IntegrableOn Q_abs S.dom volume
  hΛ_int : IntegrableOn Λ_cool S.dom volume
  hJm_cd : ContDiffOn ℝ 1 (fun x => ρ x • u x) S.dom
  hJm_cont : ContinuousOn (fun x => ρ x • u x) (closure S.dom)
  hJm_trace : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L,
    IntegrableOn (fun x => inner ℝ (ρ x • u x) (outwardNormal S.Φ_eff x)) (S.surf φ) (S.σ φ)
  hJE_cd : ContDiffOn ℝ 1
    (fun x => (ρ x * ((1 / 2 : ℝ) * ‖u x‖ ^ 2 + h x + S.Φ_eff x)) • u x + q_nonadv x) S.dom
  hJE_cont : ContinuousOn
    (fun x => (ρ x * ((1 / 2 : ℝ) * ‖u x‖ ^ 2 + h x + S.Φ_eff x)) • u x + q_nonadv x) (closure S.dom)
  hJE_trace : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L,
    IntegrableOn (fun x => inner ℝ
      ((ρ x * ((1 / 2 : ℝ) * ‖u x‖ ^ 2 + h x + S.Φ_eff x)) • u x + q_nonadv x)
      (outwardNormal S.Φ_eff x)) (S.surf φ) (S.σ φ)
  hFnonadv_trace : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L,
    IntegrableOn (fun x => inner ℝ (q_nonadv x) (outwardNormal S.Φ_eff x)) (S.surf φ) (S.σ φ)
  hKin_trace : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L,
    IntegrableOn (fun x => ρ x * (inner ℝ (u x) (outwardNormal S.Φ_eff x)) ^ 3) (S.surf φ) (S.σ φ)
  mass_cons : ∀ x ∈ S.dom, div3 (fun y => ρ y • u y) x = 0
  energy_cons : ∀ x ∈ S.dom,
    div3 (fun y => (ρ y * ((1 / 2 : ℝ) * ‖u y‖ ^ 2 + h y + S.Φ_eff y)) • u y + q_nonadv y) x =
      Q_abs x - Λ_cool x

namespace SteadyFlow

variable {S : RocheShell} (F : SteadyFlow S)

/-- Normal velocity component `u_n = u · n̂`. -/
noncomputable def u_n (x : Point3) : ℝ :=
  inner ℝ (F.u x) (outwardNormal S.Φ_eff x)

/-- Mass flux across equipotential `Σ_φ`: `Mdot(φ) = ∮_{Σ_φ} ρ u_n dS`. -/
noncomputable def MdotAt (φ : ℝ) : ℝ :=
  ∫ x in S.surf φ, F.ρ x * F.u_n x ∂(S.σ φ)

/-- Constant mass-loss rate `Mdot = Mdot(Φ₀)`. -/
noncomputable def Mdot : ℝ := F.MdotAt S.Φ₀

/-- Non-advective outward energy flux `F_nonadv(φ) = ∮_{Σ_φ} q_nonadv · n̂ dS` (Eq. (10)). -/
noncomputable def F_nonadv (φ : ℝ) : ℝ :=
  ∫ x in S.surf φ, inner ℝ (F.q_nonadv x) (outwardNormal S.Φ_eff x) ∂(S.σ φ)

/-- Outward non-gravitational energy flux `F_tot(φ)` across `Σ_φ` (Eq. (9)). -/
noncomputable def F_tot (φ : ℝ) : ℝ :=
  ∫ x in S.surf φ,
    (F.ρ x * F.u_n x * ((1 / 2 : ℝ) * ‖F.u x‖ ^ 2 + F.h x) +
      inner ℝ (F.q_nonadv x) (outwardNormal S.Φ_eff x)) ∂(S.σ φ)

/-- Shell heating density per unit potential `Q̃(φ) = ∮_{Σ_φ} Q_abs / |∇Φ_eff| dS` (Eq. (11)). -/
noncomputable def Q_tilde (φ : ℝ) : ℝ :=
  ∫ x in S.surf φ, F.Q_abs x / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)

/-- Shell cooling density per unit potential `C̃(φ) = ∮_{Σ_φ} Λ_cool / |∇Φ_eff| dS` (Eq. (11)). -/
noncomputable def C_tilde (φ : ℝ) : ℝ :=
  ∫ x in S.surf φ, F.Λ_cool x / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)

/-- Total deposited radiative heating power `P_XUV = ∫_𝒟 Q_abs dV` (Eq. (12)). -/
noncomputable def P_XUV : ℝ :=
  ∫ x in S.dom, F.Q_abs x

/-- Total available input power `E_in = F_tot(Φ₀) + P_XUV` (Eq. (12)). -/
noncomputable def E_in : ℝ :=
  F.F_tot S.Φ₀ + F.P_XUV

/-- Dimensionless energy-limited efficiency `y = Mdot · ΔΦ / E_in` (Eq. (15)). -/
noncomputable def dimY : ℝ :=
  F.Mdot * S.dPhi / F.E_in

/-- Dimensionless 3D cooling parameter `Γ_3D = Λ₀ E_in / (2 G_max ΔΦ²)` (Eq. (15)). -/
noncomputable def gamma3D (Λ₀ : ℝ) : ℝ :=
  Λ₀ * F.E_in / (2 * S.G_max * S.dPhi ^ 2)

/-- Non-rotating cooling parameter `Γ₀ = Λ₀ E_in / (8π G M_p ΔΦ²)` (Theorem 1(4), Theorem 3). -/
noncomputable def gamma0 (Λ₀ : ℝ) : ℝ :=
  Λ₀ * F.E_in / (8 * Real.pi * S.G * S.M_p * S.dPhi ^ 2)

end SteadyFlow

/-! ### 5. Open-field magnetic partition -/

/-- Time-independent measurable open/closed magnetic partition `Σ_φ = Σ_φ^open ⊔ Σ_φ^closed` (Theorem 3). -/
structure OpenFieldPartition (S : RocheShell) where
  surf_open : ℝ → Set Point3
  measurableSet_open : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L, MeasurableSet (surf_open φ)
  sub_surf : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L, surf_open φ ⊆ S.surf φ

namespace OpenFieldPartition

variable {S : RocheShell} (P : OpenFieldPartition S)

/-- Open-field gravitational flux `G_open(φ) = ∫_{Σ_φ^open} |∇Φ_eff| dS` (Eq. (26)). -/
noncomputable def G_open (φ : ℝ) : ℝ :=
  ∫ x in P.surf_open φ, ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)

/-- Effective magnetospheric shielding factor `S_eff = (4π G M_p / ΔΦ) ∫_{Φ₀}^{Φ_L} G_open(φ)⁻¹ dφ` (Eq. (26)). -/
noncomputable def S_eff : ℝ :=
  (4 * Real.pi * S.G * S.M_p / S.dPhi) * ∫ φ in S.Φ₀..S.Φ_L, (P.G_open φ)⁻¹

end OpenFieldPartition

/-! ### 6. Additional library definitions for Theorems 2, 3(3), 4, and 5 -/

/-- Two-dimensional Euclidean space `ℝ²` (impact-parameter plane for XUV closure). -/
abbrev Point2 := EuclideanSpace ℝ (Fin 2)

/-- Open polar-cap solid-angle fraction `f_open(r) = 1 - √(1 - r/R_A)` for `r < R_A` and `1` for `r ≥ R_A` (Theorem 3(3)). -/
noncomputable def dipoleFOpen (R_A r : ℝ) : ℝ :=
  if r < R_A then 1 - Real.sqrt (1 - r / R_A) else 1

/-- Exact closed-form planetary dipole shielding factor `S_dip(ξ)` for `ξ = R_A / R₀ ≥ 1` (Theorem 3(3), Eq. (27)). -/
noncomputable def S_dip (ξ : ℝ) : ℝ :=
  ξ / 2 + (ξ / 2 - 1 / 4) * Real.sqrt (1 - 1 / ξ) + 1 / (2 * ξ) -
    (1 / (4 * ξ)) * Real.arcosh (Real.sqrt ξ)

/-- Kirchhoff conductive potential `K(T) = ∫_{T₀}^T κ(θ) dθ` (Theorem 4, Eq. (30)). -/
noncomputable def kirchhoffK (κ : ℝ → ℝ) (T₀ T : ℝ) : ℝ :=
  ∫ θ in T₀..T, κ θ

/-- Conductive entropy potential `Ψ(T) = ∫_{T₀}^T √(κ(θ)) / θ dθ` (Theorem 4, Eq. (30)). -/
noncomputable def entropyPsi (κ : ℝ → ℝ) (T₀ T : ℝ) : ℝ :=
  ∫ θ in T₀..T, Real.sqrt (κ θ) / θ

/-- Closed-form self-consistent XUV optical-depth cooling closure upper bound (Theorem 5(a)(2), Eq. (39)). -/
noncomputable def closureUpperBound (F_XUV β_opt A_star E0plus : ℝ) : ℝ :=
  (F_XUV * β_opt / 2 +
    Real.sqrt ((F_XUV * β_opt / 2) ^ 2 + F_XUV * A_star + E0plus)) ^ 2 - E0plus

/-- Map `(b, x) ∈ ℝ² × ℝ ↦ (x, b₀, b₁) ∈ ℝ³` aligning the illumination axis with `e₀`. -/
noncomputable def beamPoint (b : Point2) (x : ℝ) : Point3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, b 0, b 1]

/-- Orthogonal impact-parameter projection `π_⊥(r) = (r₁, r₂) ∈ ℝ²`. -/
noncomputable def impactParam (r : Point3) : Point2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![r 1, r 2]

/-- Escape cone `{v ∈ ℝ³ : v·n̂ > 0 ∧ ‖v‖ ≥ v_esc}` at an exobase point with outward normal `n̂` (Theorem 5(b)). -/
def escapeCone (n_hat : Point3) (v_esc : ℝ) : Set Point3 :=
  {v : Point3 | 0 < inner ℝ v n_hat ∧ v_esc ≤ ‖v‖}

/-- Local escaping number flux `j_esc = ∫_{v·n̂ > 0, ‖v‖ ≥ v_esc} (v·n̂) dμ(v)` for a velocity measure `μ` (Theorem 5(b)). -/
noncomputable def jEsc (μ : Measure Point3) (n_hat : Point3) (v_esc : ℝ) : ℝ :=
  ∫ v in escapeCone n_hat v_esc, inner ℝ v n_hat ∂μ

/-- Local outgoing escaping kinetic energy flux `q_esc = ∫_{v·n̂ > 0, ‖v‖ ≥ v_esc} ½ m ‖v‖² (v·n̂) dμ(v)` (Theorem 5(b)). -/
noncomputable def qEsc (μ : Measure Point3) (n_hat : Point3) (m v_esc : ℝ) : ℝ :=
  ∫ v in escapeCone n_hat v_esc, (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * inner ℝ v n_hat ∂μ

namespace RocheShell

/-- Gravity-weighted equipotential average `ḡ(φ) = G_grav(φ)⁻¹ ∮_{Σ_φ} g |∇Φ_eff| dS` (Theorem 4, Eq. (30)). -/
noncomputable def surfAvg (S : RocheShell) (g : Point3 → ℝ) (φ : ℝ) : ℝ :=
  (S.G_grav φ)⁻¹ * ∫ x in S.surf φ, g x * ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)

/-- Potential Dirichlet energy `I_Φ = ∫_{𝒟_m} |∇Φ_eff|² dV` on `𝒟_m = {Φ₀ < Φ_eff < Φ_m}` (Theorem 4(2)). -/
noncomputable def I_Phi (S : RocheShell) (Φ_m : ℝ) : ℝ :=
  ∫ x in S.domBand S.Φ₀ Φ_m, ‖grad3 S.Φ_eff x‖ ^ 2

end RocheShell

namespace SteadyFlow

variable {S : RocheShell} (F : SteadyFlow S)

/-- Gravity-weighted equipotential rms normal velocity squared `u_{rms,Φ}²(φ)` (Eq. (21)). -/
noncomputable def uRmsSq (φ : ℝ) : ℝ :=
  (S.G_grav φ)⁻¹ * ∫ x in S.surf φ, (F.u_n x) ^ 2 * ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)

/-- Harmonic-mean inverse squared effective velocity `1 / u_eff²` (Eq. (21)). -/
noncomputable def invUeffSq : ℝ :=
  (S.dPhi)⁻¹ * ∫ φ in S.Φ₀..S.Φ_L, (4 * Real.pi * S.G * S.M_p) / (S.G_grav φ * F.uRmsSq φ)

end SteadyFlow

/-- Steady 3D ion continuity balance `∇·(n_+ u) = Γ_ion n₀ - α_B n_+²` on `𝒟` (Theorem 2(b), Eq. (25)). -/
structure IonFlow (S : RocheShell) where
  n_ion : Point3 → ℝ
  n_neut : Point3 → ℝ
  u : Point3 → Point3
  Γ_ion : Point3 → ℝ
  α_B : Point3 → ℝ
  hn_ion : ∀ x, 0 ≤ n_ion x
  hn_ion_meas : Measurable n_ion
  hn_neut : ∀ x, 0 ≤ n_neut x
  hΓ_nonneg : ∀ x, 0 ≤ Γ_ion x
  hIonSrc_int : IntegrableOn (fun x => Γ_ion x * n_neut x) S.dom volume
  hRecomb_int : IntegrableOn (fun x => α_B x * (n_ion x) ^ 2) S.dom volume
  hFlux_cd : ContDiffOn ℝ 1 (fun x => n_ion x • u x) S.dom
  hFlux_cont : ContinuousOn (fun x => n_ion x • u x) (closure S.dom)
  hFlux_trace : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L,
    IntegrableOn (fun x => inner ℝ (n_ion x • u x) (outwardNormal S.Φ_eff x)) (S.surf φ) (S.σ φ)
  ion_cont : ∀ x ∈ S.dom,
    div3 (fun y => n_ion y • u y) x = Γ_ion x * n_neut x - α_B x * (n_ion x) ^ 2

namespace IonFlow

variable {S : RocheShell} (I : IonFlow S)

/-- Net ion flux across `Σ_φ`: `Ndot_+(φ) = ∮_{Σ_φ} n_+ u_n dS`. -/
noncomputable def NdotAt (φ : ℝ) : ℝ :=
  ∫ x in S.surf φ, I.n_ion x * inner ℝ (I.u x) (outwardNormal S.Φ_eff x) ∂(S.σ φ)

/-- Total modeled volumetric ionization events `N_phot = ∫_𝒟 Γ_ion n₀ dV`. -/
noncomputable def N_phot : ℝ :=
  ∫ x in S.dom, I.Γ_ion x * I.n_neut x

/-- Gravity-weighted equipotential rms normal velocity squared for ion flow. -/
noncomputable def uRmsSq (φ : ℝ) : ℝ :=
  (S.G_grav φ)⁻¹ * ∫ x in S.surf φ,
    (inner ℝ (I.u x) (outwardNormal S.Φ_eff x)) ^ 2 * ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)

/-- Inverse squared effective speed `1 / u_{eff,+}²` on `[Φ_ion, Φ_L]` (Theorem 2(b)(2)). -/
noncomputable def invUeffPlusSq (Φ_ion : ℝ) : ℝ :=
  (S.Φ_L - Φ_ion)⁻¹ *
    ∫ φ in Φ_ion..S.Φ_L, (4 * Real.pi * S.G * S.M_p) / (S.G_grav φ * I.uRmsSq φ)

end IonFlow

/-- Smooth positive temperature field `T ∈ C¹(cl 𝒟_m)` with positive scalar Fourier conductivity
`κ ∈ C((0,∞),(0,∞))` on a nested subshell `𝒟_m = {Φ₀ < Φ_eff < Φ_m}` (Theorem 4). -/
structure ConductionState (S : RocheShell) (Φ_m : ℝ) where
  hΦm_gt : S.Φ₀ < Φ_m
  hΦm_le : Φ_m ≤ S.Φ_L
  T : Point3 → ℝ
  T₀ : ℝ
  κ : ℝ → ℝ
  hT_pos : ∀ x ∈ closure (S.domBand S.Φ₀ Φ_m), 0 < T x
  hT₀_pos : 0 < T₀
  hT_cd : ContDiffOn ℝ 1 T (S.domBand S.Φ₀ Φ_m)
  hT_cont : ContinuousOn T (closure (S.domBand S.Φ₀ Φ_m))
  hGradT_cont : ContinuousOn (grad3 T) (closure (S.domBand S.Φ₀ Φ_m))
  hκ_cont : ContinuousOn κ (Set.Ioi 0)
  hκ_pos : ∀ θ > 0, 0 < κ θ
  hK_int : IntegrableOn (fun x => kirchhoffK κ T₀ (T x)) (S.domBand S.Φ₀ Φ_m) volume
  hPsi_int : IntegrableOn (fun x => entropyPsi κ T₀ (T x)) (S.domBand S.Φ₀ Φ_m) volume
  hGradK_dot_int : IntegrableOn
    (fun x => inner ℝ (grad3 (fun y => kirchhoffK κ T₀ (T y)) x) (grad3 S.Φ_eff x))
    (S.domBand S.Φ₀ Φ_m) volume
  hGradPsi_sq_int : IntegrableOn
    (fun x => ‖grad3 (fun y => entropyPsi κ T₀ (T y)) x‖ ^ 2)
    (S.domBand S.Φ₀ Φ_m) volume
  hGradPhi_sq_int : IntegrableOn
    (fun x => ‖grad3 S.Φ_eff x‖ ^ 2)
    (S.domBand S.Φ₀ Φ_m) volume
  hK_surf_int : ∀ φ ∈ Set.Icc S.Φ₀ Φ_m,
    IntegrableOn (fun x => kirchhoffK κ T₀ (T x) * ‖grad3 S.Φ_eff x‖) (S.surf φ) (S.σ φ)
  hPsi_surf_int : ∀ φ ∈ Set.Icc S.Φ₀ Φ_m,
    IntegrableOn (fun x => entropyPsi κ T₀ (T x) * ‖grad3 S.Φ_eff x‖) (S.surf φ) (S.σ φ)

namespace ConductionState

variable {S : RocheShell} {Φ_m : ℝ} (C : ConductionState S Φ_m)

/-- Conductive heat flux `q_cond = -κ(T) ∇T`. -/
noncomputable def q_cond (x : Point3) : Point3 :=
  (-C.κ (C.T x)) • grad3 C.T x

/-- Outward conductive flux across `Σ_φ`: `F_cond(φ) = ∮_{Σ_φ} q_cond · n̂ dS`. -/
noncomputable def F_cond (φ : ℝ) : ℝ :=
  ∫ x in S.surf φ, inner ℝ (C.q_cond x) (outwardNormal S.Φ_eff x) ∂(S.σ φ)

/-- Potential-averaged downward conductive power `P_cond^↓ = ΔΦ_m⁻¹ ∫_{Φ₀}^{Φ_m} (-F_cond(φ)) dφ` (Eq. (31)). -/
noncomputable def P_cond_down : ℝ :=
  (Φ_m - S.Φ₀)⁻¹ * ∫ φ in S.Φ₀..Φ_m, -C.F_cond φ

/-- Conductive entropy-production rate `S_cond = ∫_{𝒟_m} |∇Ψ(T)|² dV` (Theorem 4(2)). -/
noncomputable def S_cond : ℝ :=
  ∫ x in S.domBand S.Φ₀ Φ_m, ‖grad3 (fun y => entropyPsi C.κ C.T₀ (C.T y)) x‖ ^ 2

end ConductionState

/-! ### 7. Compared theorem statements (all 31 declarations) -/

namespace Paper

open MeasureTheory Filter Topology
open scoped ContDiff

/-- Lemma 1(2): Exact Gauss's law on rotating/oblate/tidal Roche equipotentials. -/
theorem lemma_1_gauss_law (S : RocheShell)
    {φ : ℝ} (hφ : φ ∈ Set.Icc S.Φ₀ S.Φ_L)
    (hreg : ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)), grad3 S.Φ_eff x ≠ 0) :
    S.G_grav φ = 4 * Real.pi * S.G * S.M_p - 2 * S.Ω ^ 2 * S.V_int φ ∧
    S.G_grav φ ≤ S.G_max ∧
    S.G_max ≤ 4 * Real.pi * S.G * S.M_p := by
  sorry

/-- Lemma 1(3): Divided-gradient coarea formula derived from Federer's weighted coarea formula. -/
theorem lemma_1_coarea_div_grad (S : RocheShell)
    {φ₁ φ₂ : ℝ} (h1 : S.Φ₀ ≤ φ₁) (h12 : φ₁ ≤ φ₂) (h2 : φ₂ ≤ S.Φ_L)
    (f : Point3 → ℝ) (hf : IntegrableOn f (S.domBand φ₁ φ₂) volume) :
    (∀ᵐ φ ∂(volume.restrict (Set.Ioo φ₁ φ₂)),
      IntegrableOn (fun x => f x / ‖grad3 S.Φ_eff x‖) (S.surf φ) (S.σ φ)) ∧
    IntervalIntegrable (fun φ => ∫ x in S.surf φ, f x / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)) volume φ₁ φ₂ ∧
    ∫ x in S.domBand φ₁ φ₂, f x =
      ∫ φ in φ₁..φ₂, ∫ x in S.surf φ, f x / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ) := by
  sorry

/-- Lemma 2: Exact equipotential mass conservation and energy-flux identity. -/
theorem lemma_2_energy_flux (S : RocheShell) (F : SteadyFlow S)
    {φ : ℝ} (hφ : φ ∈ Set.Icc S.Φ₀ S.Φ_L) :
    F.MdotAt φ = F.Mdot ∧
    F.F_tot φ - F.F_tot S.Φ₀ + F.Mdot * (φ - S.Φ₀) =
      (∫ s in S.Φ₀..φ, F.Q_tilde s) - (∫ s in S.Φ₀..φ, F.C_tilde s) := by
  sorry

/-- Theorem 1(1): Exact 3D Roche–Gauss–Hölder transcendental escape law. -/
theorem thm_1_transcendental (S : RocheShell) (F : SteadyFlow S)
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
  sorry

/-- Theorem 1(2) & Appendix A.1: Scalar cubic consequence of (2.16), and for `Γ > 0` Cardano uniqueness and `1.0714` ratio. -/
theorem thm_1_cardano_envelope :
    (∀ Γ y : ℝ, 0 ≤ Γ → 0 ≤ y → y ≤ 1 → 1 - y ≥ transcRHS Γ y → y + 2 * Γ * y ^ 3 ≤ 1) ∧
    (∀ Γ : ℝ, 0 < Γ →
      0 < cardanoRoot Γ ∧ cardanoRoot Γ < 1 ∧
      cardanoRoot Γ + 2 * Γ * (cardanoRoot Γ) ^ 3 = 1 ∧
      (∀ y : ℝ, 0 < y → y + 2 * Γ * y ^ 3 = 1 → y = cardanoRoot Γ) ∧
      (∀ y_star : ℝ, 0 < y_star → y_star < 1 → 1 - y_star = transcRHS Γ y_star →
        1 ≤ cardanoRoot Γ / y_star ∧ cardanoRoot Γ / y_star ≤ 1.0714)) := by
  sorry

/-- Theorem 1(3): Exact asymptotic strong-cooling law and planetary-mass cancellation. -/
theorem thm_1_strong_cooling (S : RocheShell) (F : SteadyFlow S)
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
  sorry

/-- Theorem 1 (`Λ₀ = 0` energy-limit branch): Exact 3D Roche energy limit without cooling. -/
theorem thm_1_energy_limit_zero_cooling (S : RocheShell) (F : SteadyFlow S)
    (hExit : 0 ≤ F.F_tot S.Φ_L) :
    F.Mdot * S.dPhi ≤ F.E_in ∧ (0 < F.E_in → F.dimY ≤ 1) := by
  sorry

/-- Theorem 1(5) & Appendix A.1: Ballistic supremum bounds (`Γ > 0`) and `(2 Γ)^(-1/3)`-normalized limit. -/
theorem thm_1_ballistic_sharpness :
    (∀ Γ : ℝ, 0 < Γ → 0 < ballisticY Γ ∧ ballisticY Γ ≤ (4 * Γ) ^ (-(1 : ℝ) / 3)) ∧
    Tendsto ballisticY (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun Γ => ballisticY Γ / (2 * Γ) ^ (-(1 : ℝ) / 3)) atTop
      (𝓝 ((2 : ℝ) ^ (-(1 : ℝ) / 3))) := by
  sorry

/-- Theorem 2(a): 3D arbitrary-recirculation recombination law (steady). -/
theorem thm_2a_recirculation (S : RocheShell) (F : SteadyFlow S)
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
  sorry

/-- Theorem 2(a) (averaged integration step): Quadratic bound given `hBudget`, `hCS`, and integrability/positivity. -/
theorem thm_2a_averaged_quadratic_law
    {Φ₀ Φ_L G M_p Λ₀ meanMdot meanEin : ℝ}
    {C_bar G_grav uRmsSq : ℝ → ℝ}
    (hΦ : Φ₀ < Φ_L) (hG : 0 < G) (hMp : 0 < M_p) (hΛ₀ : 0 < Λ₀)
    (hMdot : 0 ≤ meanMdot)
    (hBudget : meanMdot * (Φ_L - Φ₀) + ∫ φ in Φ₀..Φ_L, C_bar φ ≤ meanEin)
    (hC_int : IntervalIntegrable C_bar volume Φ₀ Φ_L)
    (hCS : ∀ᵐ φ ∂(volume.restrict (Set.Ioo Φ₀ Φ_L)),
      Λ₀ * meanMdot ^ 2 / (G_grav φ * uRmsSq φ) ≤ C_bar φ)
    (hDenPos : ∀ᵐ φ ∂(volume.restrict (Set.Ioo Φ₀ Φ_L)), 0 < G_grav φ * uRmsSq φ)
    (hInvInt : IntervalIntegrable
      (fun φ => (4 * Real.pi * G * M_p) / (G_grav φ * uRmsSq φ)) volume Φ₀ Φ_L) :
    let dPhi := Φ_L - Φ₀
    let invUeffSq := dPhi⁻¹ * ∫ φ in Φ₀..Φ_L, (4 * Real.pi * G * M_p) / (G_grav φ * uRmsSq φ)
    meanMdot * dPhi + (Λ₀ * dPhi * invUeffSq / (4 * Real.pi * G * M_p)) * meanMdot ^ 2 ≤
      meanEin := by
  sorry

/-- Theorem 2(a)(iii) (Fatou integration step): Cooling floor given `hBudget`, `hB_lim`, `hLiminf`, and `hL_int`. -/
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
  sorry

/-- Theorem 2(b)(1) (standalone photon limit): Requires only `α_B ≥ 0` on `S.dom`. -/
theorem thm_2b_photon_limit (S : RocheShell) (I : IonFlow S)
    (hα_nonneg : ∀ x ∈ S.dom, 0 ≤ I.α_B x) :
    I.NdotAt S.Φ_L - I.NdotAt S.Φ₀ ≤ I.N_phot := by
  sorry

/-- Theorem 2(b): 3D Owen–Alvarez photon limit and post-ionization-front recombination law. -/
theorem thm_2b_partial_ionization (S : RocheShell) (I : IonFlow S)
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
  sorry

/-- Theorem 3(1): 3D open-field variable-`G_open` cubic ceiling. -/
theorem thm_3_open_field_cubic (S : RocheShell) (F : SteadyFlow S)
    (P : OpenFieldPartition S)
    {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀)
    (hG_pos : 0 < S.G_grav S.Φ_L)
    (hMdot : 0 ≤ F.Mdot)
    (hEin_nonneg : 0 ≤ F.E_in)
    (hcool : ∀ x ∈ S.dom, Λ₀ * (F.ρ x) ^ 2 ≤ F.Λ_cool x)
    (hClosed : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)),
      ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ \ P.surf_open φ)), F.u_n x = 0)
    (hOpen_nonneg : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)),
      ∀ᵐ x ∂((S.σ φ).restrict (P.surf_open φ)), 0 ≤ F.u_n x)
    (hH12 : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)), 0 ≤ F.F_nonadv φ)
    (hH13 : 0 ≤ F.F_tot S.Φ_L)
    (hGopen_pos : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)), 0 < P.G_open φ)
    (hSeff_int : IntervalIntegrable (fun φ => (P.G_open φ)⁻¹) volume S.Φ₀ S.Φ_L) :
    1 ≤ P.S_eff ∧
    (F.Mdot * S.dPhi) ^ 2 +
      (Λ₀ * S.dPhi * P.S_eff / (4 * Real.pi * S.G * S.M_p)) * F.Mdot ^ 3 ≤ F.E_in ^ 2 ∧
    (0 < F.E_in →
      F.dimY ^ 2 + 2 * F.gamma0 Λ₀ * P.S_eff * F.dimY ^ 3 ≤ 1 ∧
      F.Mdot ≤ (4 * Real.pi * S.G * S.M_p / (Λ₀ * S.dPhi * P.S_eff)) ^ ((1 : ℝ) / 3) *
        F.E_in ^ ((2 : ℝ) / 3)) := by
  sorry

/-- Corollary 1 / Theorem 1(4): Additional rotating bound `y² + 2 Γ₀ S_rot y³ ≤ 1`. -/
theorem cor_1_rotating_bound (S : RocheShell) (F : SteadyFlow S)
    {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀)
    (hΩ_pos : 0 < S.Ω)
    (hV_pos : 0 < S.V_int S.Φ₀ ∨ 0 < S.V_int S.Φ_L)
    (hG_pos : 0 < S.G_grav S.Φ_L)
    (hMdot : 0 ≤ F.Mdot)
    (hEin : 0 < F.E_in)
    (hcool : ∀ x ∈ S.dom, Λ₀ * (F.ρ x) ^ 2 ≤ F.Λ_cool x)
    (hH11 : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)),
      ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)), 0 ≤ F.u_n x)
    (hH12 : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)), 0 ≤ F.F_nonadv φ)
    (hH13 : 0 ≤ F.F_tot S.Φ_L)
    (hSrot_int : IntervalIntegrable
      (fun φ => (4 * Real.pi * S.G * S.M_p - 2 * S.Ω ^ 2 * S.V_int φ)⁻¹) volume S.Φ₀ S.Φ_L) :
    1 < S.S_rot ∧
    F.dimY ^ 2 + 2 * F.gamma0 Λ₀ * S.S_rot * F.dimY ^ 3 ≤ 1 := by
  sorry

/-- Theorem 3(2): 3D open-field arbitrary-recirculation recombination law. -/
theorem thm_3_open_field_recomb (S : RocheShell) (F : SteadyFlow S)
    (P : OpenFieldPartition S)
    {Λ₀ u_max : ℝ} (hΛ₀ : 0 < Λ₀) (humax : 0 < u_max)
    (hG_pos : 0 < S.G_grav S.Φ_L)
    (hMdot : 0 ≤ F.Mdot)
    (hExit : 0 ≤ F.F_tot S.Φ_L)
    (hcool : ∀ x ∈ S.dom, Λ₀ * (F.ρ x) ^ 2 ≤ F.Λ_cool x)
    (hClosed : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)),
      ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ \ P.surf_open φ)), F.u_n x = 0)
    (hUnSq_open : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)),
      IntegrableOn (fun x => (F.u_n x) ^ 2 * ‖grad3 S.Φ_eff x‖) (P.surf_open φ) (S.σ φ) ∧
      ∫ x in P.surf_open φ, (F.u_n x) ^ 2 * ‖grad3 S.Φ_eff x‖ ∂(S.σ φ) ≤
        P.G_open φ * u_max ^ 2)
    (hGopen_pos : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)), 0 < P.G_open φ)
    (hSeff_int : IntervalIntegrable (fun φ => (P.G_open φ)⁻¹) volume S.Φ₀ S.Φ_L) :
    F.Mdot * S.dPhi +
      (Λ₀ * S.dPhi * P.S_eff / (4 * Real.pi * S.G * S.M_p * u_max ^ 2)) * F.Mdot ^ 2 ≤ F.E_in ∧
    (0 < F.E_in →
      F.Mdot ≤ P.S_eff ^ (-(1 : ℝ) / 2) *
        Real.sqrt (4 * Real.pi * S.G * S.M_p * u_max ^ 2 / (Λ₀ * S.dPhi)) *
        Real.sqrt F.E_in) := by
  sorry

/-- Theorem 3 (degenerate closed-level branch): `u_n = 0` a.e. on `Σ_φ` forces `Mdot = 0`. -/
theorem thm_3_closed_zero_outflow (S : RocheShell) (F : SteadyFlow S)
    {φ : ℝ} (hφ : φ ∈ Set.Icc S.Φ₀ S.Φ_L)
    (hZero : ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)), F.u_n x = 0) :
    F.Mdot = 0 := by
  sorry

/-- Theorem 3(3) & Appendix A.2: Closed form (`ξ ≥ 1`) and properties of the dipole integral `S_dip(ξ)`. -/
theorem thm_3_dipole_closed_form :
    (∀ ξ : ℝ, 1 ≤ ξ →
      (1 / ξ) * (1 + ∫ u in (1 / ξ)..1, (u ^ 2 * (1 - Real.sqrt (1 - u)))⁻¹) = S_dip ξ) ∧
    S_dip 1 = 1 ∧
    (∀ ξ : ℝ, 1 < ξ → S_dip ξ < ξ) ∧
    Asymptotics.IsBigO atTop
      (fun ξ : ℝ => S_dip ξ - (ξ - 1 / 2 + (9 - 2 * Real.log (4 * ξ)) / (16 * ξ)))
      (fun ξ : ℝ => ξ ^ (-2 : ℤ)) := by
  sorry

/-- Theorem 4(1): Exact 3D potential-averaged downward conduction identity. -/
theorem thm_4_conduction_identity (S : RocheShell) {Φ_m : ℝ} (C : ConductionState S Φ_m)
    (hreg_m : ∀ᵐ x ∂((S.σ Φ_m).restrict (S.surf Φ_m)), grad3 S.Φ_eff x ≠ 0)
    (hG0_pos : 0 < S.G_grav S.Φ₀) (hGm_pos : 0 < S.G_grav Φ_m) :
    C.P_cond_down =
      (S.G_grav Φ_m *
          (S.surfAvg (fun x => kirchhoffK C.κ C.T₀ (C.T x)) Φ_m -
           S.surfAvg (fun x => kirchhoffK C.κ C.T₀ (C.T x)) S.Φ₀) +
        2 * S.Ω ^ 2 *
          ∫ x in S.domBand S.Φ₀ Φ_m,
            (kirchhoffK C.κ C.T₀ (C.T x) -
              S.surfAvg (fun x => kirchhoffK C.κ C.T₀ (C.T x)) S.Φ₀)) / (Φ_m - S.Φ₀) ∧
    (S.Ω = 0 →
      C.P_cond_down =
        (4 * Real.pi * S.G * S.M_p / (Φ_m - S.Φ₀)) *
          (S.surfAvg (fun x => kirchhoffK C.κ C.T₀ (C.T x)) Φ_m -
           S.surfAvg (fun x => kirchhoffK C.κ C.T₀ (C.T x)) S.Φ₀)) := by
  sorry

/-- Theorem 4(1b): Necessary 3D hydrostatic heating condition with outer-boundary sign hypothesis. -/
theorem thm_4_hydrostatic_heating (S : RocheShell) {Φ_m : ℝ}
    (C : ConductionState S Φ_m) (F : SteadyFlow S)
    (S_Poynt : Point3 → Point3)
    (hHydro : ∀ x, F.u x = 0)
    (hFlux : ∀ x, F.q_nonadv x = C.q_cond x + S_Poynt x)
    (hOuterSign : 0 ≤ F.F_nonadv S.Φ_L)
    (hFcond_int : IntervalIntegrable C.F_cond volume S.Φ₀ Φ_m)
    (hFpoynt_int : IntervalIntegrable
      (fun φ => ∫ x in S.surf φ, inner ℝ (S_Poynt x) (outwardNormal S.Φ_eff x) ∂(S.σ φ))
      volume S.Φ₀ Φ_m)
    (hFpoynt_trace : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L,
      IntegrableOn (fun x => inner ℝ (S_Poynt x) (outwardNormal S.Φ_eff x)) (S.surf φ) (S.σ φ))
    (hFcond_trace : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L,
      IntegrableOn (fun x => inner ℝ (C.q_cond x) (outwardNormal S.Φ_eff x)) (S.surf φ) (S.σ φ)) :
    let F_Poynt := fun φ =>
      ∫ x in S.surf φ, inner ℝ (S_Poynt x) (outwardNormal S.Φ_eff x) ∂(S.σ φ)
    F.P_XUV + (Φ_m - S.Φ₀)⁻¹ * ∫ φ in S.Φ₀..Φ_m, F_Poynt φ ≥ C.P_cond_down ∧
    ((∀ φ ∈ Set.Icc S.Φ₀ Φ_m, F_Poynt φ ≤ 0) → F.P_XUV ≥ C.P_cond_down) := by
  sorry

/-- Theorem 4(2): 3D conductive entropy-production floor and a.e. proportional-gradient equality iff. -/
theorem thm_4_entropy_floor (S : RocheShell) {Φ_m : ℝ} (C : ConductionState S Φ_m)
    (hreg_m : ∀ᵐ x ∂((S.σ Φ_m).restrict (S.surf Φ_m)), grad3 S.Φ_eff x ≠ 0)
    (hG0_pos : 0 < S.G_grav S.Φ₀) (hGm_pos : 0 < S.G_grav Φ_m)
    (hPhi_int : IntegrableOn S.Φ_eff (S.domBand S.Φ₀ Φ_m) volume)
    (hPhi_cont : ContinuousOn S.Φ_eff (closure (S.domBand S.Φ₀ Φ_m))) :
    let num :=
      S.G_grav Φ_m *
          (S.surfAvg (fun x => entropyPsi C.κ C.T₀ (C.T x)) Φ_m -
           S.surfAvg (fun x => entropyPsi C.κ C.T₀ (C.T x)) S.Φ₀) +
        2 * S.Ω ^ 2 *
          ∫ x in S.domBand S.Φ₀ Φ_m,
            (entropyPsi C.κ C.T₀ (C.T x) -
              S.surfAvg (fun x => entropyPsi C.κ C.T₀ (C.T x)) S.Φ₀)
    0 < S.I_Phi Φ_m ∧
    S.I_Phi Φ_m = S.G_grav Φ_m * (Φ_m - S.Φ₀) +
        2 * S.Ω ^ 2 * ∫ x in S.domBand S.Φ₀ Φ_m, (S.Φ_eff x - S.Φ₀) ∧
    S.I_Phi Φ_m ≤ S.G_grav S.Φ₀ * (Φ_m - S.Φ₀) ∧
    S.G_grav S.Φ₀ * (Φ_m - S.Φ₀) ≤ 4 * Real.pi * S.G * S.M_p * (Φ_m - S.Φ₀) ∧
    C.S_cond ≥ num ^ 2 / S.I_Phi Φ_m ∧
    (S.Ω = 0 →
      C.S_cond ≥ (4 * Real.pi * S.G * S.M_p / (Φ_m - S.Φ₀)) *
        (S.surfAvg (fun x => entropyPsi C.κ C.T₀ (C.T x)) Φ_m -
         S.surfAvg (fun x => entropyPsi C.κ C.T₀ (C.T x)) S.Φ₀) ^ 2) ∧
    (C.S_cond = num ^ 2 / S.I_Phi Φ_m ↔
      ∃ α : ℝ, ∀ᵐ x ∂(volume.restrict (S.domBand S.Φ₀ Φ_m)),
        grad3 (fun y => entropyPsi C.κ C.T₀ (C.T y)) x = α • grad3 S.Φ_eff x) := by
  sorry

/-- Theorem 4(3): Spitzer and power-law conductivity closed forms for `κ₀, p, T₀, T_m > 0`. -/
theorem thm_4_closed_forms
    {κ₀ p T₀ T_m : ℝ} (hκ₀ : 0 < κ₀) (hp : 0 < p) (hT₀ : 0 < T₀) (hTm : 0 < T_m) :
    kirchhoffK (fun θ => κ₀ * θ ^ p) T₀ T_m =
      (κ₀ / (p + 1)) * (T_m ^ (p + 1) - T₀ ^ (p + 1)) ∧
    entropyPsi (fun θ => κ₀ * θ ^ p) T₀ T_m =
      (2 * Real.sqrt κ₀ / p) * (T_m ^ (p / 2) - T₀ ^ (p / 2)) ∧
    kirchhoffK (fun θ => κ₀ * θ ^ ((5 : ℝ) / 2)) T₀ T_m =
      (2 / 7 : ℝ) * κ₀ * (T_m ^ ((7 : ℝ) / 2) - T₀ ^ ((7 : ℝ) / 2)) ∧
    entropyPsi (fun θ => κ₀ * θ ^ ((5 : ℝ) / 2)) T₀ T_m =
      (4 / 5 : ℝ) * Real.sqrt κ₀ * (T_m ^ ((5 : ℝ) / 4) - T₀ ^ ((5 : ℝ) / 4)) := by
  sorry

/-- Theorem 5(a)(1): 3D Roche-shadow Jensen law (positive beam parameters and integrable `n_abs`). -/
theorem thm_5a_roche_shadow_jensen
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
  sorry

/-- Theorem 5(a)(2): Single-cutoff optical-depth closure with shadow–disk intersection area `A_star` (no minimization). -/
theorem thm_5a_optical_depth_closure
    {F_XUV σ_abs m_abs Λ₀ R_star E0plus : ℝ}
    (hF : 0 < F_XUV) (hσ : 0 < σ_abs) (hm : 0 < m_abs)
    (hΛ₀ : 0 < Λ₀) (hR : 0 ≤ R_star) (hE0 : 0 ≤ E0plus)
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
  sorry

/-- Theorem 5(b) [1/4] (undivided in paper): Two-branch kinetic exobase envelope for finite velocity measures. -/
theorem thm_5b_kinetic_exobase_envelope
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
  sorry

/-- Theorem 5(b) [2/4] (undivided in paper): Exact Radon-measure attainment for all `λ_J > 0`. -/
theorem thm_5b_radon_attainment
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
  sorry

/-- Theorem 5(b) [3/4] (undivided in paper): Smooth compactly supported `C_c^∞(ℝ³)` `ε`-approximants with exact moments. -/
theorem thm_5b_smooth_supremum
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
  sorry

/-- Theorem 5(b) [4/4] (undivided in paper): Local bound and abstract constant-`Φ_exo` pre-split bridge. -/
theorem thm_5b_energy_bridge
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
  sorry

/-- Physical realization 1: Centrifugal term in the derivation of Eq. (2.2), `Δ(-½‖Ω×r‖²) = -2‖Ω‖²`. -/
theorem centrifugal_laplacian (Ω x : Point3) :
    div3 (grad3 (fun r => -(1 / 2 : ℝ) * ‖cross3 Ω r‖ ^ 2)) x = -2 * ‖Ω‖ ^ 2 := by
  sorry

/-- Physical realization 2: 1D spherical cold ballistic Euler radial mass/momentum identities and `[R₀, R_L]` cooling integral. -/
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
  sorry

/-- Physical realization 3: Conditional inverse-profile integral and derivative identities for
the reduced-class variational ODE given `Mdot, E_in, ΔΦ, b > 0` and `heq` (Theorem 1(5)). -/
theorem variational_ode_attainment
    {Mdot E_in ΔΦ b : ℝ}
    (hMdot : 0 < Mdot) (hEin : 0 < E_in) (hΔΦ : 0 < ΔΦ) (hb : 0 < b)
    (heq : 1 - Mdot * ΔΦ / E_in = (b / (Mdot * E_in)) * Real.log (1 + Mdot * E_in / b)) :
    (∫ t in (0 : ℝ)..0, t / (Mdot * t + b)) = 0 ∧
    (∫ t in (0 : ℝ)..E_in, t / (Mdot * t + b)) = ΔΦ ∧
    (∀ E ≥ 0, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, t / (Mdot * t + b))
      (E / (Mdot * E + b)) E) := by
  sorry

end Paper

end AtmosphericEscape

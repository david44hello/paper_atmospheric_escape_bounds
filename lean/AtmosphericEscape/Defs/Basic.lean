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
# Core definitions for Exact 3D Bounds on Planetary Atmospheric Escape

All definitions and structures used in the exported statements and compared registry declarations
stand in this single module (`AtmosphericEscape.Defs.Basic`). The prefix up to `OpenFieldPartition`
matches `RegistryChallenge.lean` in exact declaration order for `lake comparator`.

Applied shell-interface identities (weighted coarea, subshell Gauss–Green, base Gauss's law,
and the potential Poisson equation) together with the volume-difference, critical-set nullity,
and regularity hypotheses used by the shell proofs enter strictly as explicit typed fields of
`RocheShell` — never as custom Lean axioms.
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
with parameters `G, M_p > 0`, `Ω ≥ 0`, `Φ₀ < Φ_L`, and `ΔΦ_eff = -2 Ω²` in `𝒟`.

Explicit typed fields (zero custom Lean axioms) supply:
1. Federer's weighted coarea formula (`coarea_weighted`) and the 3D Gauss–Green divergence
   theorem (`gauss_green_band`) on every subshell `domBand φ₁ φ₂` with `Φ₀ ≤ φ₁ ≤ φ₂ ≤ Φ_L`
   for the supplied surfaces `surf` and measures `σ`;
2. The base Gauss-law flux identity (`gauss_law_base`) on `surf Φ₀` for `G, M_p, Ω, V_int Φ₀`;
3. Sard's a.e.-regular-value property (`ae_regular`), separate endpoint regularity on
   `Σ_{Φ₀}` and `Σ_{Φ_L}` (`ae_regular_endpoints`), and `a.e.` non-vanishing gradient on `𝒟`
   (`ae_grad_ne_zero`). -/
structure RocheShell where
  /-- Gravitational constant `G > 0`. -/
  G : ℝ
  /-- Planetary mass `M_p > 0`. -/
  M_p : ℝ
  /-- Frame angular speed magnitude `Ω = |Ω⃗| ≥ 0`. -/
  Ω : ℝ
  /-- Base equipotential level `Φ₀`. -/
  Φ₀ : ℝ
  /-- Outer/escape equipotential level `Φ_L > Φ₀`. -/
  Φ_L : ℝ
  hG : 0 < G
  hMp : 0 < M_p
  hΩ : 0 ≤ Ω
  hΦ : Φ₀ < Φ_L
  /-- Open atmospheric shell `𝒟 ⊂ ℝ³ \ B_p`. -/
  dom : Set Point3
  isOpen_dom : IsOpen dom
  /-- Effective gravitational–tidal–centrifugal potential `Φ_eff : ℝ³ → ℝ`. -/
  Φ_eff : Point3 → ℝ
  Φ_bounds : ∀ x ∈ dom, Φ₀ < Φ_eff x ∧ Φ_eff x < Φ_L
  contDiff_Φ : ContDiffOn ℝ 2 Φ_eff dom
  continuousOn_grad_Φ : ContinuousOn (grad3 Φ_eff) (closure dom)
  /-- Poisson equation `ΔΦ_eff = -2 Ω²` throughout `𝒟` (Eq. (2)). -/
  laplacian_Φ : ∀ x ∈ dom, laplacian3 Φ_eff x = -2 * Ω ^ 2
  /-- Equipotential level surfaces `Σ_φ` and surface area measures `σ_φ` for `φ ∈ [Φ₀, Φ_L]`. -/
  surf : ℝ → Set Point3
  σ : ℝ → Measure Point3
  measurableSet_surf : ∀ φ ∈ Set.Icc Φ₀ Φ_L, MeasurableSet (surf φ)
  Φ_on_surf : ∀ φ ∈ Set.Icc Φ₀ Φ_L, ∀ x ∈ surf φ, Φ_eff x = φ
  surf_sub_closure : ∀ φ ∈ Set.Icc Φ₀ Φ_L, surf φ ⊆ closure dom
  surf_interior_sub : ∀ φ ∈ Set.Ioo Φ₀ Φ_L, surf φ ⊆ dom
  integrableOn_grad_Φ : ∀ φ ∈ Set.Icc Φ₀ Φ_L,
    IntegrableOn (fun x => ‖grad3 Φ_eff x‖) (surf φ) (σ φ)
  /-- Enclosed 3D volume `V_int(φ)` inside `Σ_φ` (including planetary interior `B_p`). -/
  V_int : ℝ → ℝ
  V_int_nonneg : ∀ φ ∈ Set.Icc Φ₀ Φ_L, 0 ≤ V_int φ
  volume_band_ne_top : ∀ {φ₁ φ₂ : ℝ}, Φ₀ ≤ φ₁ → φ₁ ≤ φ₂ → φ₂ ≤ Φ_L →
    volume {x ∈ dom | φ₁ < Φ_eff x ∧ Φ_eff x < φ₂} ≠ ⊤
  V_int_diff : ∀ {φ₁ φ₂ : ℝ}, Φ₀ ≤ φ₁ → φ₁ ≤ φ₂ → φ₂ ≤ Φ_L →
    V_int φ₂ - V_int φ₁ = (volume {x ∈ dom | φ₁ < Φ_eff x ∧ Φ_eff x < φ₂}).toReal
  /-- Textbook Sard regular-value property: for a.e. `φ ∈ (Φ₀, Φ_L)`, `∇Φ_eff ≠ 0` `σ_φ`-a.e. on `Σ_φ`. -/
  ae_regular :
    ∀ᵐ φ ∂(volume.restrict (Set.Ioo Φ₀ Φ_L)),
      ∀ᵐ x ∂((σ φ).restrict (surf φ)), grad3 Φ_eff x ≠ 0
  /-- Regularity of `Σ_{Φ₀}` and `Σ_{Φ_L}` for endpoint Gauss integrals. -/
  ae_regular_endpoints :
    (∀ᵐ x ∂((σ Φ₀).restrict (surf Φ₀)), grad3 Φ_eff x ≠ 0) ∧
    (∀ᵐ x ∂((σ Φ_L).restrict (surf Φ_L)), grad3 Φ_eff x ≠ 0)
  /-- Textbook Gauss's law on the inner base surface `Σ_{Φ₀}` enclosing `B_p` of mass `M_p` (Tassoul 2000). -/
  gauss_law_base :
    ∫ x in surf Φ₀, inner ℝ (grad3 Φ_eff x) (outwardNormal Φ_eff x) ∂(σ Φ₀) =
      4 * Real.pi * G * M_p - 2 * Ω ^ 2 * V_int Φ₀
  /-- Textbook 3D Gauss–Green divergence theorem on equipotential subshells `domBand φ₁ φ₂`
  (Evans–Gariepy Thm. 4.6). -/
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
  /-- Critical-point set `{∇Φ_eff = 0}` has zero 3D Lebesgue measure in `𝒟` (Lemma 1(3) proof). -/
  ae_grad_ne_zero : ∀ᵐ x ∂(volume.restrict dom), grad3 Φ_eff x ≠ 0
  /-- Textbook Federer weighted coarea formula on `domBand φ₁ φ₂` (Federer 1969, Thm. 3.2.12):
  `∫_{𝒟_{φ₁,φ₂}} g |∇Φ_eff| dV = ∫_{φ₁}^{φ₂} (∮_{Σ_φ} g dS) dφ`. -/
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
  /-- Gas mass density `ρ > 0`. -/
  ρ : Point3 → ℝ
  /-- 3D velocity field `u`. -/
  u : Point3 → Point3
  /-- Specific enthalpy `h = e + p/ρ ≥ 0`. -/
  h : Point3 → ℝ
  /-- Combined non-advective energy flux vector `q_cond - τ·u + S_Poynt`. -/
  q_nonadv : Point3 → Point3
  /-- Volumetric radiative heating `Q_abs ≥ 0`. -/
  Q_abs : Point3 → ℝ
  /-- Volumetric radiative cooling `Λ_cool ≥ 0`. -/
  Λ_cool : Point3 → ℝ
  hρ_pos : ∀ x, 0 < ρ x
  hρ_meas : Measurable ρ
  hh_nonneg : ∀ x, 0 ≤ h x
  hQ_nonneg : ∀ x, 0 ≤ Q_abs x
  hΛ_nonneg : ∀ x, 0 ≤ Λ_cool x
  /-- Separate `L¹` integrability of heating and cooling on `𝒟`. -/
  hQ_int : IntegrableOn Q_abs S.dom volume
  hΛ_int : IntegrableOn Λ_cool S.dom volume
  /-- Smoothness and boundary trace integrability of mass flux `J_m = ρ u`. -/
  hJm_cd : ContDiffOn ℝ 1 (fun x => ρ x • u x) S.dom
  hJm_cont : ContinuousOn (fun x => ρ x • u x) (closure S.dom)
  hJm_trace : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L,
    IntegrableOn (fun x => inner ℝ (ρ x • u x) (outwardNormal S.Φ_eff x)) (S.surf φ) (S.σ φ)
  /-- Smoothness and boundary trace integrability of total-energy flux `J_E`. -/
  hJE_cd : ContDiffOn ℝ 1
    (fun x => (ρ x * ((1 / 2 : ℝ) * ‖u x‖ ^ 2 + h x + S.Φ_eff x)) • u x + q_nonadv x) S.dom
  hJE_cont : ContinuousOn
    (fun x => (ρ x * ((1 / 2 : ℝ) * ‖u x‖ ^ 2 + h x + S.Φ_eff x)) • u x + q_nonadv x) (closure S.dom)
  hJE_trace : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L,
    IntegrableOn (fun x => inner ℝ
      ((ρ x * ((1 / 2 : ℝ) * ‖u x‖ ^ 2 + h x + S.Φ_eff x)) • u x + q_nonadv x)
      (outwardNormal S.Φ_eff x)) (S.surf φ) (S.σ φ)
  /-- Component trace integrability on regular equipotentials for advective & non-advective splitting. -/
  hFnonadv_trace : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L,
    IntegrableOn (fun x => inner ℝ (q_nonadv x) (outwardNormal S.Φ_eff x)) (S.surf φ) (S.σ φ)
  hKin_trace : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L,
    IntegrableOn (fun x => ρ x * (inner ℝ (u x) (outwardNormal S.Φ_eff x)) ^ 3) (S.surf φ) (S.σ φ)
  /-- Steady mass conservation `∇·(ρ u) = 0` in `𝒟` (Eq. (7)). -/
  mass_cons : ∀ x ∈ S.dom, div3 (fun y => ρ y • u y) x = 0
  /-- Steady total-energy balance `∇·J_E = Q_abs - Λ_cool` in `𝒟` (Eq. (8)). -/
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
  /-- Integrability of volume and boundary terms for `K(T)`, `Ψ(T)`, and `Φ_eff` on `𝒟_m`. -/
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

end AtmosphericEscape

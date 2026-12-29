-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AtmosphericEscape.Defs.Basic
public import AtmosphericEscape.Examples.PhysicalRealizations
public import AtmosphericEscape.Proofs.Core
public import AtmosphericEscape.Proofs.BoundaryCases
public import AtmosphericEscape.Proofs.Thm1a_Transcendental
public import AtmosphericEscape.Proofs.Thm1b_CardanoBallistic
public import AtmosphericEscape.Proofs.Thm2_Recirculation
public import AtmosphericEscape.Proofs.Thm3a_OpenField
public import AtmosphericEscape.Proofs.Thm3b_DipoleClosedForm
public import AtmosphericEscape.Proofs.Thm4_Conduction
public import AtmosphericEscape.Proofs.Thm5a_OpticalClosure
public import AtmosphericEscape.Proofs.Thm5b_KineticExobase

/-!
# Paper Statements

Authoritative declarations mapped one-to-one to the compared results in
*Radiative Cooling Caps Atmospheric Outflow from Planets of Any Shape, Spin and Tide* (version 1).
-/

@[expose] public section

namespace AtmosphericEscape.Paper

open MeasureTheory Filter Topology AtmosphericEscape.Proofs
open scoped ContDiff

/-- Lemma 1(2): Exact Gauss's law on rotating/oblate/tidal Roche equipotentials. -/
theorem lemma_1_gauss_law (S : RocheShell)
    {φ : ℝ} (hφ : φ ∈ Set.Icc S.Φ₀ S.Φ_L)
    (hreg : ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)), grad3 S.Φ_eff x ≠ 0) :
    S.G_grav φ = 4 * Real.pi * S.G * S.M_p - 2 * S.Ω ^ 2 * S.V_int φ ∧
    S.G_grav φ ≤ S.G_max ∧
    S.G_max ≤ 4 * Real.pi * S.G * S.M_p :=
  Proofs.lemma_1_gauss_law S hφ hreg

/-- Lemma 1(3): Divided-gradient coarea formula derived from Federer's weighted coarea formula. -/
theorem lemma_1_coarea_div_grad (S : RocheShell)
    {φ₁ φ₂ : ℝ} (h1 : S.Φ₀ ≤ φ₁) (h12 : φ₁ ≤ φ₂) (h2 : φ₂ ≤ S.Φ_L)
    (f : Point3 → ℝ) (hf : IntegrableOn f (S.domBand φ₁ φ₂) volume) :
    (∀ᵐ φ ∂(volume.restrict (Set.Ioo φ₁ φ₂)),
      IntegrableOn (fun x => f x / ‖grad3 S.Φ_eff x‖) (S.surf φ) (S.σ φ)) ∧
    IntervalIntegrable (fun φ => ∫ x in S.surf φ, f x / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)) volume φ₁ φ₂ ∧
    ∫ x in S.domBand φ₁ φ₂, f x =
      ∫ φ in φ₁..φ₂, ∫ x in S.surf φ, f x / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ) :=
  Proofs.lemma_1_coarea_div_grad S h1 h12 h2 f hf

/-- Lemma 2: Exact equipotential mass conservation and energy-flux identity. -/
theorem lemma_2_energy_flux (S : RocheShell) (F : SteadyFlow S)
    {φ : ℝ} (hφ : φ ∈ Set.Icc S.Φ₀ S.Φ_L) :
    F.MdotAt φ = F.Mdot ∧
    F.F_tot φ - F.F_tot S.Φ₀ + F.Mdot * (φ - S.Φ₀) =
      (∫ s in S.Φ₀..φ, F.Q_tilde s) - (∫ s in S.Φ₀..φ, F.C_tilde s) :=
  Proofs.lemma_2_energy_flux S F hφ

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
      1 - y_star = transcRHS (F.gamma3D Λ₀) y_star → F.dimY ≤ y_star) :=
  Proofs.thm_1_part1_transcendental S F hΛ₀ hG_pos hMdot hEin hcool hH11 hH12 hH13

/-- Theorem 1(2) & Appendix A.1: Direct scalar cubic consequence of (2.16), and for `Γ > 0`
Cardano root uniqueness and `1.0714` uniform ratio for any transcendental root (no asymptotic matching). -/
theorem thm_1_cardano_envelope :
    (∀ Γ y : ℝ, 0 ≤ Γ → 0 ≤ y → y ≤ 1 → 1 - y ≥ transcRHS Γ y → y + 2 * Γ * y ^ 3 ≤ 1) ∧
    (∀ Γ : ℝ, 0 < Γ →
      0 < cardanoRoot Γ ∧ cardanoRoot Γ < 1 ∧
      cardanoRoot Γ + 2 * Γ * (cardanoRoot Γ) ^ 3 = 1 ∧
      (∀ y : ℝ, 0 < y → y + 2 * Γ * y ^ 3 = 1 → y = cardanoRoot Γ) ∧
      (∀ y_star : ℝ, 0 < y_star → y_star < 1 → 1 - y_star = transcRHS Γ y_star →
        1 ≤ cardanoRoot Γ / y_star ∧ cardanoRoot Γ / y_star ≤ 1.0714)) :=
  Proofs.thm_1_part2_cardano_envelope_and_ratio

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
        (4 * Real.pi * R₀ / (Λ₀ * S.K_tide R₀)) ^ ((1 : ℝ) / 3) * F.E_in ^ ((2 : ℝ) / 3)) :=
  Proofs.thm_1_part3_strong_cooling_mass_cancellation S F hΛ₀ hR₀ hG_pos hMdot hEin hcool hH11 hH12 hH13

/-- Theorem 1 (`Λ₀ = 0` energy-limit branch): Exact 3D Roche energy limit without cooling. -/
theorem thm_1_energy_limit_zero_cooling (S : RocheShell) (F : SteadyFlow S)
    (hExit : 0 ≤ F.F_tot S.Φ_L) :
    F.Mdot * S.dPhi ≤ F.E_in ∧ (0 < F.E_in → F.dimY ≤ 1) :=
  Proofs.thm_1_energy_limit_zero_cooling S F hExit

/-- Theorem 1(5) & Appendix A.1: Ballistic supremum bounds (`Γ > 0`) and `(2 Γ)^(-1/3)`-normalized limit. -/
theorem thm_1_ballistic_sharpness :
    (∀ Γ : ℝ, 0 < Γ → 0 < ballisticY Γ ∧ ballisticY Γ ≤ (4 * Γ) ^ (-(1 : ℝ) / 3)) ∧
    Tendsto ballisticY (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun Γ => ballisticY Γ / (2 * Γ) ^ (-(1 : ℝ) / 3)) atTop
      (𝓝 ((2 : ℝ) ^ (-(1 : ℝ) / 3))) :=
  Proofs.thm_1_part5_ballistic_euler_asymptotics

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
        Real.sqrt F.E_in) :=
  Proofs.thm_2a_steady_recirculation S F hΛ₀ hG_pos hMdot hExit hcool hUnSq_int hUrms_pos hInvInt hInvPos

/-- Theorem 2(a) (averaged integration step): Quadratic bound given averaged budget `hBudget` and shellwise floor `hCS`. -/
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
      meanEin :=
  Proofs.thm_2a_averaged_quadratic_law hΦ hG hMp hΛ₀ hMdot hBudget hC_int hCS hDenPos hInvInt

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
    ∫ φ in Φ₀..Φ_L, L φ ≤ B :=
  Proofs.thm_2a_fatou_time_average hΦ hC_nonneg hC_meas hC_int hL_nonneg hL_int hBudget hB_lim hLiminf

/-- Theorem 2(b)(1) (standalone photon limit): Requires only `α_B ≥ 0` on `S.dom`. -/
theorem thm_2b_photon_limit (S : RocheShell) (I : IonFlow S)
    (hα_nonneg : ∀ x ∈ S.dom, 0 ≤ I.α_B x) :
    I.NdotAt S.Φ_L - I.NdotAt S.Φ₀ ≤ I.N_phot :=
  Proofs.thm_2b_photon_limit S I hα_nonneg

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
        (I.NdotAt S.Φ_L) ^ 2 ≤ I.N_phot + I.NdotAt S.Φ₀ :=
  Proofs.thm_2b_partial_ionization_recombination S I hα_pos hα_lb hG_pos hNesc hΦion_lo hΦion_hi
    hOrder hUnSq_int hUrms_pos hInvInt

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
        F.E_in ^ ((2 : ℝ) / 3)) :=
  Proofs.thm_3_part1_open_field_cubic S F P hΛ₀ hG_pos hMdot hEin_nonneg hcool hClosed hOpen_nonneg hH12 hH13 hGopen_pos hSeff_int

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
    F.dimY ^ 2 + 2 * F.gamma0 Λ₀ * S.S_rot * F.dimY ^ 3 ≤ 1 :=
  Proofs.cor_1_rotating_bound S F hΛ₀ hΩ_pos hV_pos hG_pos hMdot hEin hcool hH11 hH12 hH13 hSrot_int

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
        Real.sqrt F.E_in) :=
  Proofs.thm_3_part2_open_field_recomb S F P hΛ₀ humax hG_pos hMdot hExit hcool hClosed hUnSq_open hGopen_pos hSeff_int

/-- Theorem 3 (degenerate closed-level branch): `u_n = 0` a.e. on `Σ_φ` forces `Mdot = 0`. -/
theorem thm_3_closed_zero_outflow (S : RocheShell) (F : SteadyFlow S)
    {φ : ℝ} (hφ : φ ∈ Set.Icc S.Φ₀ S.Φ_L)
    (hZero : ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)), F.u_n x = 0) :
    F.Mdot = 0 :=
  Proofs.thm_3_closed_zero_outflow S F hφ hZero

/-- Theorem 3(3) & Appendix A.2: Closed form (`ξ ≥ 1`) and properties of the dipole integral `S_dip(ξ)`. -/
theorem thm_3_dipole_closed_form :
    (∀ ξ : ℝ, 1 ≤ ξ →
      (1 / ξ) * (1 + ∫ u in (1 / ξ)..1, (u ^ 2 * (1 - Real.sqrt (1 - u)))⁻¹) = S_dip ξ) ∧
    S_dip 1 = 1 ∧
    (∀ ξ : ℝ, 1 < ξ → S_dip ξ < ξ) ∧
    Asymptotics.IsBigO atTop
      (fun ξ : ℝ => S_dip ξ - (ξ - 1 / 2 + (9 - 2 * Real.log (4 * ξ)) / (16 * ξ)))
      (fun ξ : ℝ => ξ ^ (-2 : ℤ)) :=
  Proofs.thm_3_part3_dipole_closed_form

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
           S.surfAvg (fun x => kirchhoffK C.κ C.T₀ (C.T x)) S.Φ₀)) :=
  Proofs.thm_4_part1_conduction_identity S C hreg_m hG0_pos hGm_pos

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
    ((∀ φ ∈ Set.Icc S.Φ₀ Φ_m, F_Poynt φ ≤ 0) → F.P_XUV ≥ C.P_cond_down) :=
  Proofs.thm_4_part1_hydrostatic_heating S C F S_Poynt hHydro hFlux hOuterSign hFcond_int hFpoynt_int hFpoynt_trace hFcond_trace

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
        grad3 (fun y => entropyPsi C.κ C.T₀ (C.T y)) x = α • grad3 S.Φ_eff x) :=
  Proofs.thm_4_part2_entropy_floor S C hreg_m hG0_pos hGm_pos hPhi_int hPhi_cont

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
      (4 / 5 : ℝ) * Real.sqrt κ₀ * (T_m ^ ((5 : ℝ) / 4) - T₀ ^ ((5 : ℝ) / 4)) :=
  Proofs.thm_4_part3_spitzer_and_power_law hκ₀ hp hT₀ hTm

/-- Theorem 5(a)(1): 3D Roche-shadow Jensen law (for positive beam parameters and integrable `n_abs`). -/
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
      F_XUV * min A_Roche (σ_abs * M_abs / m_abs) :=
  Proofs.thm_5a_part1_roche_shadow_jensen hF hσ hm hD_meas hD_pos hD_fin hn_nonneg hn_supp hn_int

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
    P_XUV_abs ≤ closureUpperBound F_XUV β_opt A_star E0plus :=
  Proofs.thm_5a_part2_optical_depth_closure hF hσ hm hΛ₀ hR hE0 hDom_meas hDom_fin hD_meas hD_fin hProj hn_nonneg hn_supp hn_le_ρ hρ_nonneg hn_int hρ_sq_int hBudget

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
        n * v_th * min (Real.sqrt (3 / 2 : ℝ)) (3 / (2 * Real.sqrt lamJ))) :=
  Proofs.thm_5b_part1_kinetic_envelope μ hn_hat hm hkB hT hv hn_pos hMom2_int hT_def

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
        n * min (Real.sqrt (3 * k_B * T_kin / m)) (3 * k_B * T_kin / (m * v_esc)) :=
  Proofs.thm_5b_part2_radon_attainment hn_hat hn hm hkB hT hv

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
        ∫ v in escapeCone n_hat v_esc, inner ℝ v n_hat * f v :=
  Proofs.thm_5b_part3_smooth_supremum hn_hat hn hm hkB hT hv hε

/-- Theorem 5(b) [4/4] (undivided in paper): Local kinetic-energy bound and abstract constant-`Φ_exo` pre-split bridge
for integrable fluxes satisfying inward-zero and integrated bound-population conditions. -/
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
          (Φ_L - Φ_exo) :=
  Proofs.thm_5b_part4_energy_and_hydrodynamic_bridge μ hm hv hvesc hMom3_int hMom1_int

/-- Physical realization 1: Centrifugal term in the derivation of Eq. (2.2), `Δ(-½‖Ω×r‖²) = -2‖Ω‖²`. -/
theorem centrifugal_laplacian (Ω x : Point3) :
    div3 (grad3 (fun r => -(1 / 2 : ℝ) * ‖cross3 Ω r‖ ^ 2)) x = -2 * ‖Ω‖ ^ 2 :=
  Examples.centrifugal_laplacian Ω x

/-- Physical realization 2: 1D spherical cold ballistic Euler radial mass-flux and momentum identities
and finite-shell `[R₀, R_L]` cooling integral. -/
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
        Real.log ((K_inf + Mdot * (G * M_p / R₀)) / (K_inf + Mdot * (G * M_p / R_L))) :=
  Examples.cold_ballistic_euler_realization hG hMp hR₀ hR hMdot hΛ₀ hu

/-- Physical realization 3: Conditional inverse-profile integral and derivative identities for
the reduced-class variational ODE given `Mdot, E_in, ΔΦ, b > 0` and `heq` (Theorem 1(5)). -/
theorem variational_ode_attainment
    {Mdot E_in ΔΦ b : ℝ}
    (hMdot : 0 < Mdot) (hEin : 0 < E_in) (hΔΦ : 0 < ΔΦ) (hb : 0 < b)
    (heq : 1 - Mdot * ΔΦ / E_in = (b / (Mdot * E_in)) * Real.log (1 + Mdot * E_in / b)) :
    (∫ t in (0 : ℝ)..0, t / (Mdot * t + b)) = 0 ∧
    (∫ t in (0 : ℝ)..E_in, t / (Mdot * t + b)) = ΔΦ ∧
    (∀ E ≥ 0, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, t / (Mdot * t + b))
      (E / (Mdot * E + b)) E) :=
  Examples.variational_ode_attainment hMdot hEin hΔΦ hb heq

end AtmosphericEscape.Paper

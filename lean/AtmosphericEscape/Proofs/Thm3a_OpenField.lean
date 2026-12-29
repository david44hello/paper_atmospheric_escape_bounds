-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AtmosphericEscape.Defs.Basic
public import AtmosphericEscape.Proofs.Core
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Theorem 3(1)–(2) & Corollary 1: 3D MHD Open-Field-Line Suppression Law
-/

@[expose] public section

namespace AtmosphericEscape.Proofs

open MeasureTheory Filter Topology

private lemma sub_intervalIntegrable {f : ℝ → ℝ} {a₂ b₂ a b : ℝ} (h : a₂ ≤ b₂)
    (hf : IntervalIntegrable f volume a₂ b₂)
    (ha : a ∈ Set.Icc a₂ b₂) (hb : b ∈ Set.Icc a₂ b₂) :
    IntervalIntegrable f volume a b := by
  apply hf.mono_set
  rw [Set.uIcc_of_le h]
  exact Set.uIcc_subset_Icc ha hb

private lemma sum_range_sub_rev (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (f k - f (k + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma ae_surf_mem_dom (S : RocheShell) :
    ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)),
      ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)), x ∈ S.dom := by
  let f : Point3 → ℝ := Set.indicator S.domᶜ (fun _ => (1 : ℝ))
  have hf_nn : ∀ x, 0 ≤ f x := by
    intro x
    dsimp only [f]
    by_cases hx : x ∈ S.domᶜ
    · rw [Set.indicator_of_mem hx]; norm_num
    · rw [Set.indicator_of_notMem hx]
  have hf_zero : ∀ x ∈ S.domBand S.Φ₀ S.Φ_L, f x = 0 := by
    intro x hx
    dsimp only [f]
    exact Set.indicator_of_notMem (fun (h : x ∈ S.domᶜ) => h hx.1) _
  have hf_int : IntegrableOn f (S.domBand S.Φ₀ S.Φ_L) volume :=
    IntegrableOn.congr_fun integrableOn_zero (fun x hx => (hf_zero x hx).symm)
      (isOpen_domBand S S.Φ₀ S.Φ_L).measurableSet
  obtain ⟨hco_surf, hco_int, hco_eq⟩ := lemma_1_coarea_div_grad S le_rfl S.hΦ.le le_rfl f hf_int
  have hdom_zero : ∫ x in S.domBand S.Φ₀ S.Φ_L, f x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hf_zero
  let g : ℝ → ℝ := fun φ => ∫ x in S.surf φ, f x / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)
  have hg_nn : ∀ φ, 0 ≤ g φ := fun φ =>
    integral_nonneg (fun x => div_nonneg (hf_nn x) (norm_nonneg _))
  have hg_int_zero : ∫ φ in S.Φ₀..S.Φ_L, g φ = 0 := hco_eq.symm.trans hdom_zero
  have hg_ae_Ioc : g =ᵐ[volume.restrict (Set.Ioc S.Φ₀ S.Φ_L)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae S.hΦ.le
      (Eventually.of_forall hg_nn) hco_int).mp hg_int_zero
  have hg_ae : g =ᵐ[volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)] 0 := by
    rwa [← restrict_Ioo_eq_restrict_Ioc] at hg_ae_Ioc
  filter_upwards [hco_surf, hg_ae, S.ae_regular] with φ h_int_φ hg_φ hreg_φ
  change g φ = 0 at hg_φ
  have hx_zero : (fun x => f x / ‖grad3 S.Φ_eff x‖) =ᵐ[(S.σ φ).restrict (S.surf φ)] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun x => div_nonneg (hf_nn x) (norm_nonneg _)) h_int_φ).mp hg_φ
  filter_upwards [hx_zero, hreg_φ] with x hx0 hgrad
  change f x / ‖grad3 S.Φ_eff x‖ = 0 at hx0
  have hnorm_ne : ‖grad3 S.Φ_eff x‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
  have hfx0 : f x = 0 := (div_eq_zero_iff.mp hx0).resolve_right hnorm_ne
  by_contra hxdom
  have hfx1 : f x = 1 := by
    dsimp only [f]
    exact Set.indicator_of_mem (show x ∈ S.domᶜ from hxdom) _
  linarith

private lemma one_le_S_eff (S : RocheShell) (P : OpenFieldPartition S)
    (hGopen_pos : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)), 0 < P.G_open φ)
    (hSeff_int : IntervalIntegrable (fun φ => (P.G_open φ)⁻¹) volume S.Φ₀ S.Φ_L) :
    1 ≤ P.S_eff := by
  have hdPhi : 0 < S.dPhi := sub_pos.mpr S.hΦ
  let M : ℝ := 4 * Real.pi * S.G * S.M_p
  have hM : 0 < M := by
    dsimp only [M]
    have := Real.pi_pos; have := S.hG; have := S.hMp
    positivity
  have hae_le : (fun _ : ℝ => M⁻¹) ≤ᵐ[volume.restrict (Set.Icc S.Φ₀ S.Φ_L)]
      (fun φ => (P.G_open φ)⁻¹) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, S.ae_regular, hGopen_pos] with
      φ hφ hreg hGpos
    have hφ_Icc : φ ∈ Set.Icc S.Φ₀ S.Φ_L := Set.Ioo_subset_Icc_self hφ
    have hG_le_grav : P.G_open φ ≤ S.G_grav φ := by
      unfold OpenFieldPartition.G_open RocheShell.G_grav
      exact setIntegral_mono_set (S.integrableOn_grad_Φ φ hφ_Icc)
        (Eventually.of_forall (fun _ => norm_nonneg _))
        (P.sub_surf φ hφ_Icc).eventuallySubset
    obtain ⟨_, hgrav_le_max, hmax_le⟩ := lemma_1_gauss_law S hφ_Icc hreg
    exact inv_anti₀ hGpos ((hG_le_grav.trans hgrav_le_max).trans hmax_le)
  have hint_le : ∫ _ in S.Φ₀..S.Φ_L, M⁻¹ ≤ ∫ φ in S.Φ₀..S.Φ_L, (P.G_open φ)⁻¹ :=
    intervalIntegral.integral_mono_ae_restrict S.hΦ.le intervalIntegrable_const hSeff_int hae_le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  unfold OpenFieldPartition.S_eff
  change 1 ≤ (M / S.dPhi) * ∫ φ in S.Φ₀..S.Φ_L, (P.G_open φ)⁻¹
  calc (1 : ℝ)
      = (M * M⁻¹) * (S.dPhi * (S.dPhi)⁻¹) := by
          rw [mul_inv_cancel₀ hM.ne', mul_inv_cancel₀ hdPhi.ne', mul_one]
    _ = (M / S.dPhi) * ((S.Φ_L - S.Φ₀) * M⁻¹) := by
          unfold RocheShell.dPhi; rw [div_eq_mul_inv]; ring
    _ ≤ (M / S.dPhi) * ∫ φ in S.Φ₀..S.Φ_L, (P.G_open φ)⁻¹ :=
          mul_le_mul_of_nonneg_left hint_le (div_nonneg hM.le hdPhi.le)

private lemma coarea_Q_C (S : RocheShell) (F : SteadyFlow S) :
    IntervalIntegrable F.Q_tilde volume S.Φ₀ S.Φ_L ∧
    (F.P_XUV = ∫ φ in S.Φ₀..S.Φ_L, F.Q_tilde φ) ∧
    (∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)),
      IntegrableOn (fun x => F.Λ_cool x / ‖grad3 S.Φ_eff x‖) (S.surf φ) (S.σ φ)) ∧
    IntervalIntegrable F.C_tilde volume S.Φ₀ S.Φ_L := by
  have hQ_band : IntegrableOn F.Q_abs (S.domBand S.Φ₀ S.Φ_L) volume := by
    rw [domBand_eq_dom]
    exact F.hQ_int
  obtain ⟨_, hQ_int, hQ_eq⟩ := lemma_1_coarea_div_grad S le_rfl S.hΦ.le le_rfl F.Q_abs hQ_band
  have hPXUV : F.P_XUV = ∫ φ in S.Φ₀..S.Φ_L, F.Q_tilde φ := by
    have hdom : ∫ x in S.domBand S.Φ₀ S.Φ_L, F.Q_abs x = F.P_XUV := by
      rw [domBand_eq_dom]
      rfl
    exact hdom.symm.trans hQ_eq
  have hΛ_band : IntegrableOn F.Λ_cool (S.domBand S.Φ₀ S.Φ_L) volume := by
    rw [domBand_eq_dom]
    exact F.hΛ_int
  obtain ⟨hC_surf, hC_int, _⟩ := lemma_1_coarea_div_grad S le_rfl S.hΦ.le le_rfl F.Λ_cool hΛ_band
  exact ⟨hQ_int, hPXUV, hC_surf, hC_int⟩

private lemma Mdot_eq_open_integral (S : RocheShell) (F : SteadyFlow S)
    (P : OpenFieldPartition S)
    {φ : ℝ} (hφ : φ ∈ Set.Icc S.Φ₀ S.Φ_L)
    (hClosed_φ : ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ \ P.surf_open φ)), F.u_n x = 0) :
    IntegrableOn (fun x => F.ρ x * F.u_n x) (S.surf φ) (S.σ φ) ∧
    F.Mdot = ∫ x in P.surf_open φ, F.ρ x * F.u_n x ∂(S.σ φ) := by
  have hJm : IntegrableOn (fun x => F.ρ x * F.u_n x) (S.surf φ) (S.σ φ) := by
    refine (F.hJm_trace φ hφ).congr_fun (fun x _ => ?_) (S.measurableSet_surf φ hφ)
    unfold SteadyFlow.u_n
    exact real_inner_smul_left (F.u x) (outwardNormal S.Φ_eff x) (F.ρ x)
  refine ⟨hJm, ?_⟩
  have hMdot_eq : F.Mdot = F.MdotAt φ := (lemma_2_energy_flux S F hφ).1.symm
  rw [hMdot_eq]
  unfold SteadyFlow.MdotAt
  have hsdiff := setIntegral_sdiff₀ (P.measurableSet_open φ hφ).nullMeasurableSet
    hJm (P.sub_surf φ hφ)
  have hzero : ∫ x in S.surf φ \ P.surf_open φ, F.ρ x * F.u_n x ∂(S.σ φ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hClosed_φ] with x hx
    change F.ρ x * F.u_n x = 0
    rw [hx, mul_zero]
  linarith

private lemma u_n_sq_le_norm_sq (S : RocheShell) (F : SteadyFlow S) (x : Point3) :
    (F.u_n x) ^ 2 ≤ ‖F.u x‖ ^ 2 := by
  have hnorm_n : ‖outwardNormal S.Φ_eff x‖ ≤ 1 := by
    unfold outwardNormal
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    by_cases h0 : ‖grad3 S.Φ_eff x‖ = 0
    · rw [h0, inv_zero, mul_zero]; exact zero_le_one
    · rw [inv_mul_cancel₀ h0]
  have habs : |F.u_n x| ≤ ‖F.u x‖ := by
    unfold SteadyFlow.u_n
    calc |inner ℝ (F.u x) (outwardNormal S.Φ_eff x)|
        ≤ ‖F.u x‖ * ‖outwardNormal S.Φ_eff x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖F.u x‖ * 1 := mul_le_mul_of_nonneg_left hnorm_n (norm_nonneg _)
      _ = ‖F.u x‖ := mul_one _
  obtain ⟨h1, h2⟩ := abs_le.mp habs
  nlinarith

private lemma kin_open_le_two_F_tot (S : RocheShell) (F : SteadyFlow S)
    (P : OpenFieldPartition S)
    {φ : ℝ} (hφ : φ ∈ Set.Icc S.Φ₀ S.Φ_L)
    (hClosed_φ : ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ \ P.surf_open φ)), F.u_n x = 0)
    (hOpen_φ : ∀ᵐ x ∂((S.σ φ).restrict (P.surf_open φ)), 0 ≤ F.u_n x)
    (hNonadv_φ : 0 ≤ F.F_nonadv φ) :
    IntegrableOn (fun x => F.ρ x * (F.u_n x) ^ 3) (P.surf_open φ) (S.σ φ) ∧
    ∫ x in P.surf_open φ, F.ρ x * (F.u_n x) ^ 3 ∂(S.σ φ) ≤ 2 * F.F_tot φ := by
  have hs : MeasurableSet (S.surf φ) := S.measurableSet_surf φ hφ
  have ho : MeasurableSet (P.surf_open φ) := P.measurableSet_open φ hφ
  have hsub : P.surf_open φ ⊆ S.surf φ := P.sub_surf φ hφ
  have hKin : IntegrableOn (fun x => F.ρ x * (F.u_n x) ^ 3) (S.surf φ) (S.σ φ) :=
    F.hKin_trace φ hφ
  have hKin_open : IntegrableOn (fun x => F.ρ x * (F.u_n x) ^ 3) (P.surf_open φ) (S.σ φ) :=
    hKin.mono_set hsub
  refine ⟨hKin_open, ?_⟩
  let adv : Point3 → ℝ := fun x => F.ρ x * F.u_n x * ((1 / 2 : ℝ) * ‖F.u x‖ ^ 2 + F.h x)
  let nonadv : Point3 → ℝ := fun x => inner ℝ (F.q_nonadv x) (outwardNormal S.Φ_eff x)
  have hFtot_int : IntegrableOn (fun x => adv x + nonadv x) (S.surf φ) (S.σ φ) := by
    have hJE := F.hJE_trace φ hφ
    have hJm := (F.hJm_trace φ hφ).const_mul φ
    refine (hJE.sub hJm).congr_fun (fun x hx => ?_) hs
    have hΦx : S.Φ_eff x = φ := S.Φ_on_surf φ hφ x hx
    dsimp [adv, nonadv, SteadyFlow.u_n]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hΦx]
    ring
  have hNonadv_int : IntegrableOn nonadv (S.surf φ) (S.σ φ) := F.hFnonadv_trace φ hφ
  have hAdv_int : IntegrableOn adv (S.surf φ) (S.σ φ) := by
    refine (hFtot_int.sub hNonadv_int).congr_fun (fun x _ => ?_) hs
    dsimp [adv, nonadv]
    ring
  have hFtot_split : F.F_tot φ = (∫ x in S.surf φ, adv x ∂(S.σ φ)) + F.F_nonadv φ := by
    unfold SteadyFlow.F_tot SteadyFlow.F_nonadv
    exact integral_add hAdv_int hNonadv_int
  have hAdv_sdiff : ∫ x in S.surf φ \ P.surf_open φ, adv x ∂(S.σ φ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hClosed_φ] with x hx
    change adv x = 0
    dsimp only [adv]
    rw [hx]
    ring
  have hAdv_eq_open : ∫ x in S.surf φ, adv x ∂(S.σ φ) = ∫ x in P.surf_open φ, adv x ∂(S.σ φ) := by
    have hsdiff := setIntegral_sdiff₀ ho.nullMeasurableSet hAdv_int hsub
    linarith
  have hKin_le_adv : (1 / 2 : ℝ) * (∫ x in P.surf_open φ, F.ρ x * (F.u_n x) ^ 3 ∂(S.σ φ)) ≤
      ∫ x in P.surf_open φ, adv x ∂(S.σ φ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hKin_open.const_mul (1 / 2)) (hAdv_int.mono_set hsub)
    filter_upwards [hOpen_φ] with x hun_nn
    dsimp only [adv]
    have hρ_nn : 0 ≤ F.ρ x := (F.hρ_pos x).le
    have hh_nn : 0 ≤ F.h x := F.hh_nonneg x
    have husq : (F.u_n x) ^ 2 ≤ ‖F.u x‖ ^ 2 := u_n_sq_le_norm_sq S F x
    have hprod_nn : 0 ≤ F.ρ x * F.u_n x := mul_nonneg hρ_nn hun_nn
    calc (1 / 2 : ℝ) * (F.ρ x * (F.u_n x) ^ 3)
        = (F.ρ x * F.u_n x) * ((1 / 2 : ℝ) * (F.u_n x) ^ 2 + 0) := by ring
      _ ≤ (F.ρ x * F.u_n x) * ((1 / 2 : ℝ) * ‖F.u x‖ ^ 2 + F.h x) := by
          apply mul_le_mul_of_nonneg_left _ hprod_nn
          linarith
  linarith

private lemma three_mul_le_add3_of_cube_le {τ ξ η ζ : ℝ}
    (hτ : 0 ≤ τ) (hξ : 0 ≤ ξ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hcube : τ ^ 3 ≤ ξ * η * ζ) :
    3 * τ ≤ ξ + η + ζ := by
  have _ := hτ
  let a : ℝ := ξ ^ ((1 : ℝ) / 3)
  let b : ℝ := η ^ ((1 : ℝ) / 3)
  let c : ℝ := ζ ^ ((1 : ℝ) / 3)
  have ha : 0 ≤ a := Real.rpow_nonneg hξ _
  have hb : 0 ≤ b := Real.rpow_nonneg hη _
  have hc : 0 ≤ c := Real.rpow_nonneg hζ _
  have ha3 : a ^ 3 = ξ := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hξ,
      show ((1 : ℝ) / 3) * (3 : ℕ) = (1 : ℝ) by norm_num, Real.rpow_one]
  have hb3 : b ^ 3 = η := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη,
      show ((1 : ℝ) / 3) * (3 : ℕ) = (1 : ℝ) by norm_num, Real.rpow_one]
  have hc3 : c ^ 3 = ζ := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hζ,
      show ((1 : ℝ) / 3) * (3 : ℕ) = (1 : ℝ) by norm_num, Real.rpow_one]
  have hamgm : 3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
    have hdiff : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    linarith [show (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) =
      2 * (a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c)) by ring]
  have habc_nn : 0 ≤ a * b * c := by positivity
  have hτ_le_abc : τ ≤ a * b * c := by
    have h3 : τ ^ 3 ≤ (a * b * c) ^ 3 := by
      calc τ ^ 3 ≤ ξ * η * ζ := hcube
        _ = a ^ 3 * b ^ 3 * c ^ 3 := by rw [ha3, hb3, hc3]
        _ = (a * b * c) ^ 3 := by ring
    by_contra! hlt
    have hpos1 : 0 < τ - a * b * c := sub_pos.mpr hlt
    have hpos2 : 0 < τ ^ 2 + τ * (a * b * c) + (a * b * c) ^ 2 := by
      have : 0 < τ := lt_of_le_of_lt habc_nn hlt
      positivity
    have hpos3 : 0 < τ ^ 3 - (a * b * c) ^ 3 := by
      calc 0 < (τ - a * b * c) * (τ ^ 2 + τ * (a * b * c) + (a * b * c) ^ 2) :=
            mul_pos hpos1 hpos2
        _ = τ ^ 3 - (a * b * c) ^ 3 := by ring
    linarith
  rw [← ha3, ← hb3, ← hc3]
  linarith

private lemma cube_integral_le_mul3
    {μ : Measure Point3} {t U V W : Point3 → ℝ}
    (ht_int : Integrable t μ) (hU_int : Integrable U μ)
    (hV_int : Integrable V μ) (hW_int : Integrable W μ)
    (ht_nn : ∀ᵐ x ∂μ, 0 ≤ t x) (hU_nn : ∀ᵐ x ∂μ, 0 ≤ U x)
    (hV_nn : ∀ᵐ x ∂μ, 0 ≤ V x) (hW_nn : ∀ᵐ x ∂μ, 0 ≤ W x)
    (hpoint : ∀ᵐ x ∂μ, (t x) ^ 3 ≤ U x * V x * W x) :
    (∫ x, t x ∂μ) ^ 3 ≤ (∫ x, U x ∂μ) * (∫ x, V x ∂μ) * (∫ x, W x ∂μ) := by
  let IU : ℝ := ∫ x, U x ∂μ
  let IV : ℝ := ∫ x, V x ∂μ
  let IW : ℝ := ∫ x, W x ∂μ
  let It : ℝ := ∫ x, t x ∂μ
  have hIU_nn : 0 ≤ IU := integral_nonneg_of_ae hU_nn
  have hIV_nn : 0 ≤ IV := integral_nonneg_of_ae hV_nn
  have hIW_nn : 0 ≤ IW := integral_nonneg_of_ae hW_nn
  have hIt_nn : 0 ≤ It := integral_nonneg_of_ae ht_nn
  have heps : ∀ ε : ℝ, 0 < ε → It ^ 3 ≤ (IU + ε) * (IV + ε) * (IW + ε) := by
    intro ε hε
    let A : ℝ := IU + ε
    let B : ℝ := IV + ε
    let C : ℝ := IW + ε
    have hA : 0 < A := by dsimp only [A]; linarith
    have hB : 0 < B := by dsimp only [B]; linarith
    have hC : 0 < C := by dsimp only [C]; linarith
    have hABC : 0 < A * B * C := mul_pos (mul_pos hA hB) hC
    let D : ℝ := (A * B * C) ^ ((1 : ℝ) / 3)
    have hD : 0 < D := Real.rpow_pos_of_pos hABC _
    have hD3 : D ^ 3 = A * B * C := by
      dsimp only [D]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hABC.le,
        show ((1 : ℝ) / 3) * (3 : ℕ) = (1 : ℝ) by norm_num, Real.rpow_one]
    have hae_bound : (fun x => (3 * D⁻¹) * t x) ≤ᵐ[μ]
        (fun x => A⁻¹ * U x + B⁻¹ * V x + C⁻¹ * W x) := by
      filter_upwards [ht_nn, hU_nn, hV_nn, hW_nn, hpoint] with x htx hUx hVx hWx hpx
      have hτ : 0 ≤ D⁻¹ * t x := mul_nonneg (inv_nonneg.mpr hD.le) htx
      have hξ : 0 ≤ A⁻¹ * U x := mul_nonneg (inv_nonneg.mpr hA.le) hUx
      have hη : 0 ≤ B⁻¹ * V x := mul_nonneg (inv_nonneg.mpr hB.le) hVx
      have hζ : 0 ≤ C⁻¹ * W x := mul_nonneg (inv_nonneg.mpr hC.le) hWx
      have hcube : (D⁻¹ * t x) ^ 3 ≤ (A⁻¹ * U x) * (B⁻¹ * V x) * (C⁻¹ * W x) := by
        calc (D⁻¹ * t x) ^ 3
            = (D ^ 3)⁻¹ * (t x) ^ 3 := by rw [mul_pow, inv_pow]
          _ = (A * B * C)⁻¹ * (t x) ^ 3 := by rw [hD3]
          _ ≤ (A * B * C)⁻¹ * (U x * V x * W x) :=
              mul_le_mul_of_nonneg_left hpx (inv_nonneg.mpr hABC.le)
          _ = (A⁻¹ * U x) * (B⁻¹ * V x) * (C⁻¹ * W x) := by
              rw [mul_inv_rev, mul_inv_rev]; ring
      have h3 := three_mul_le_add3_of_cube_le hτ hξ hη hζ hcube
      linarith
    have hUV_int : Integrable (fun x => A⁻¹ * U x + B⁻¹ * V x) μ :=
      (hU_int.const_mul A⁻¹).add (hV_int.const_mul B⁻¹)
    have hRHS_int : Integrable (fun x => A⁻¹ * U x + B⁻¹ * V x + C⁻¹ * W x) μ :=
      hUV_int.add (hW_int.const_mul C⁻¹)
    have hint_le := integral_mono_ae (ht_int.const_mul (3 * D⁻¹)) hRHS_int hae_bound
    rw [integral_const_mul,
      integral_add hUV_int (hW_int.const_mul C⁻¹),
      integral_add (hU_int.const_mul A⁻¹) (hV_int.const_mul B⁻¹),
      integral_const_mul, integral_const_mul, integral_const_mul] at hint_le
    change (3 * D⁻¹) * It ≤ A⁻¹ * IU + B⁻¹ * IV + C⁻¹ * IW at hint_le
    have hA_le : A⁻¹ * IU ≤ 1 := by
      calc A⁻¹ * IU ≤ A⁻¹ * A :=
            mul_le_mul_of_nonneg_left (by dsimp only [A]; linarith) (inv_nonneg.mpr hA.le)
        _ = 1 := inv_mul_cancel₀ hA.ne'
    have hB_le : B⁻¹ * IV ≤ 1 := by
      calc B⁻¹ * IV ≤ B⁻¹ * B :=
            mul_le_mul_of_nonneg_left (by dsimp only [B]; linarith) (inv_nonneg.mpr hB.le)
        _ = 1 := inv_mul_cancel₀ hB.ne'
    have hC_le : C⁻¹ * IW ≤ 1 := by
      calc C⁻¹ * IW ≤ C⁻¹ * C :=
            mul_le_mul_of_nonneg_left (by dsimp only [C]; linarith) (inv_nonneg.mpr hC.le)
        _ = 1 := inv_mul_cancel₀ hC.ne'
    have hDinv_It : D⁻¹ * It ≤ 1 := by
      rw [mul_assoc] at hint_le
      linarith
    have hIt_le_D : It ≤ D := by
      calc It = D * (D⁻¹ * It) := by rw [← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul]
        _ ≤ D * 1 := mul_le_mul_of_nonneg_left hDinv_It hD.le
        _ = D := mul_one D
    have hcube_diff : 0 ≤ D ^ 3 - It ^ 3 := by
      calc 0 ≤ (D - It) * (D ^ 2 + D * It + It ^ 2) :=
            mul_nonneg (sub_nonneg.mpr hIt_le_D) (by positivity)
        _ = D ^ 3 - It ^ 3 := by ring
    dsimp only [A, B, C] at hD3
    linarith [hD3]
  by_contra! hlt
  let δ : ℝ := It ^ 3 - IU * IV * IW
  have hδ : 0 < δ := sub_pos.mpr hlt
  let K : ℝ := IU * IV + IV * IW + IW * IU + IU + IV + IW + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  let ε : ℝ := min 1 (δ / (2 * K))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le2 : ε ≤ δ / (2 * K) := min_le_right _ _
  have hεK : ε * K ≤ δ / 2 := by
    have h1 : ε * (2 * K) ≤ δ := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp hε_le2
    linarith
  have hε2 : ε ^ 2 ≤ ε := by
    calc ε ^ 2 = ε * ε := sq ε
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hε_le1 hε_pos.le
      _ = ε := one_mul ε
  have hε3 : ε ^ 3 ≤ ε := by
    calc ε ^ 3 = ε ^ 2 * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (hε2.trans hε_le1) hε_pos.le
      _ = ε := one_mul ε
  have hexp : (IU + ε) * (IV + ε) * (IW + ε) ≤ IU * IV * IW + ε * K := by
    dsimp only [K]
    have h1 : ε ^ 2 * (IU + IV + IW) ≤ ε * (IU + IV + IW) :=
      mul_le_mul_of_nonneg_right hε2 (by linarith)
    linarith [show (IU + ε) * (IV + ε) * (IW + ε) =
      IU * IV * IW + ε * (IU * IV + IV * IW + IW * IU) + ε ^ 2 * (IU + IV + IW) + ε ^ 3 by ring]
  have hbound := heps ε hε_pos
  dsimp only [δ] at hεK
  linarith

private lemma sq_integral_le_mul2
    {μ : Measure Point3} {s V Z : Point3 → ℝ}
    (hs_int : Integrable s μ) (hV_int : Integrable V μ) (hZ_int : Integrable Z μ)
    (hIs_nn : 0 ≤ ∫ x, s x ∂μ)
    (hV_nn : ∀ᵐ x ∂μ, 0 ≤ V x) (hZ_nn : ∀ᵐ x ∂μ, 0 ≤ Z x)
    (hpoint : ∀ᵐ x ∂μ, (s x) ^ 2 ≤ V x * Z x) :
    (∫ x, s x ∂μ) ^ 2 ≤ (∫ x, V x ∂μ) * (∫ x, Z x ∂μ) := by
  let IV : ℝ := ∫ x, V x ∂μ
  let IZ : ℝ := ∫ x, Z x ∂μ
  let Is : ℝ := ∫ x, s x ∂μ
  have hIV_nn : 0 ≤ IV := integral_nonneg_of_ae hV_nn
  have hIZ_nn : 0 ≤ IZ := integral_nonneg_of_ae hZ_nn
  have heps : ∀ ε : ℝ, 0 < ε → Is ^ 2 ≤ (IV + ε) * (IZ + ε) := by
    intro ε hε
    let A : ℝ := IV + ε
    let B : ℝ := IZ + ε
    have hA : 0 < A := by dsimp only [A]; linarith
    have hB : 0 < B := by dsimp only [B]; linarith
    have hAB : 0 < A * B := mul_pos hA hB
    let D : ℝ := Real.sqrt (A * B)
    have hD : 0 < D := Real.sqrt_pos.mpr hAB
    have hD2 : D ^ 2 = A * B := Real.sq_sqrt hAB.le
    have hae_bound : (fun x => (2 * D⁻¹) * s x) ≤ᵐ[μ] (fun x => A⁻¹ * V x + B⁻¹ * Z x) := by
      filter_upwards [hV_nn, hZ_nn, hpoint] with x hVx hZx hpx
      let ξ : ℝ := A⁻¹ * V x
      let η : ℝ := B⁻¹ * Z x
      have hξ : 0 ≤ ξ := mul_nonneg (inv_nonneg.mpr hA.le) hVx
      have hη : 0 ≤ η := mul_nonneg (inv_nonneg.mpr hB.le) hZx
      by_cases hsx : s x ≤ 0
      · have h1 : (2 * D⁻¹) * s x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hsx
        have h2 : 0 ≤ ξ + η := add_nonneg hξ hη
        exact h1.trans h2
      · push Not at hsx
        have hτ_sq : ((2 * D⁻¹) * s x) ^ 2 ≤ (ξ + η) ^ 2 := by
          calc ((2 * D⁻¹) * s x) ^ 2
              = 4 * ((D ^ 2)⁻¹ * (s x) ^ 2) := by rw [mul_pow, mul_pow, inv_pow]; ring
            _ = 4 * ((A * B)⁻¹ * (s x) ^ 2) := by rw [hD2]
            _ ≤ 4 * ((A * B)⁻¹ * (V x * Z x)) := by
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                exact mul_le_mul_of_nonneg_left hpx (inv_nonneg.mpr hAB.le)
            _ = 4 * ξ * η := by
                dsimp only [ξ, η]
                rw [mul_inv_rev]; ring
            _ ≤ (ξ + η) ^ 2 := by
                have : 0 ≤ (ξ - η) ^ 2 := sq_nonneg _
                linarith [show (ξ + η) ^ 2 - 4 * ξ * η = (ξ - η) ^ 2 by ring]
        by_contra! hgt
        have hpos1 : 0 < (2 * D⁻¹) * s x - (ξ + η) := sub_pos.mpr hgt
        have hpos2 : 0 < (2 * D⁻¹) * s x + (ξ + η) := by positivity
        have hpos3 : 0 < ((2 * D⁻¹) * s x) ^ 2 - (ξ + η) ^ 2 := by
          calc 0 < ((2 * D⁻¹) * s x - (ξ + η)) * ((2 * D⁻¹) * s x + (ξ + η)) :=
                mul_pos hpos1 hpos2
            _ = ((2 * D⁻¹) * s x) ^ 2 - (ξ + η) ^ 2 := by ring
        linarith
    have hRHS_int : Integrable (fun x => A⁻¹ * V x + B⁻¹ * Z x) μ :=
      (hV_int.const_mul A⁻¹).add (hZ_int.const_mul B⁻¹)
    have hint_le := integral_mono_ae (hs_int.const_mul (2 * D⁻¹)) hRHS_int hae_bound
    rw [integral_const_mul, integral_add (hV_int.const_mul A⁻¹) (hZ_int.const_mul B⁻¹),
      integral_const_mul, integral_const_mul] at hint_le
    change (2 * D⁻¹) * Is ≤ A⁻¹ * IV + B⁻¹ * IZ at hint_le
    have hA_le : A⁻¹ * IV ≤ 1 := by
      calc A⁻¹ * IV ≤ A⁻¹ * A :=
            mul_le_mul_of_nonneg_left (by dsimp only [A]; linarith) (inv_nonneg.mpr hA.le)
        _ = 1 := inv_mul_cancel₀ hA.ne'
    have hB_le : B⁻¹ * IZ ≤ 1 := by
      calc B⁻¹ * IZ ≤ B⁻¹ * B :=
            mul_le_mul_of_nonneg_left (by dsimp only [B]; linarith) (inv_nonneg.mpr hB.le)
        _ = 1 := inv_mul_cancel₀ hB.ne'
    have hDinv_Is : D⁻¹ * Is ≤ 1 := by linarith
    have hIs_le_D : Is ≤ D := by
      calc Is = D * (D⁻¹ * Is) := by rw [← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul]
        _ ≤ D * 1 := mul_le_mul_of_nonneg_left hDinv_Is hD.le
        _ = D := mul_one D
    have hsq_diff : 0 ≤ D ^ 2 - Is ^ 2 := by
      calc 0 ≤ (D - Is) * (D + Is) :=
            mul_nonneg (sub_nonneg.mpr hIs_le_D) (add_nonneg hD.le hIs_nn)
        _ = D ^ 2 - Is ^ 2 := by ring
    linarith [hD2]
  by_contra! hlt
  let δ : ℝ := Is ^ 2 - IV * IZ
  have hδ : 0 < δ := sub_pos.mpr hlt
  let K : ℝ := IV + IZ + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  let ε : ℝ := min 1 (δ / (2 * K))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le2 : ε ≤ δ / (2 * K) := min_le_right _ _
  have hεK : ε * K ≤ δ / 2 := by
    have h1 : ε * (2 * K) ≤ δ := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp hε_le2
    linarith
  have hε2 : ε ^ 2 ≤ ε := by
    calc ε ^ 2 = ε * ε := sq ε
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hε_le1 hε_pos.le
      _ = ε := one_mul ε
  have hexp : (IV + ε) * (IZ + ε) ≤ IV * IZ + ε * K := by
    dsimp only [K]
    linarith [show (IV + ε) * (IZ + ε) = IV * IZ + ε * (IV + IZ) + ε ^ 2 by ring]
  have hbound := heps ε hε_pos
  dsimp only [δ] at hεK
  linarith

private lemma convex_partition_bound
    {a b E₀ M K : ℝ} {E C g : ℝ → ℝ}
    (hab : a < b) (hM : 0 < M) (hK : 0 ≤ K)
    (hC_nn : ∀ s, 0 ≤ C s)
    (hC_int : IntervalIntegrable C volume a b)
    (hg_nn : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), 0 ≤ g s)
    (hg_int : IntervalIntegrable g volume a b)
    (hE : ∀ φ, E φ = (E₀ - M * (φ - a)) - ∫ s in a..φ, C s)
    (hEb : 0 ≤ E b)
    (hode : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), (K / (2 * E s)) * g s ≤ C s) :
    (M * (b - a)) ^ 2 + K * (∫ s in a..b, g s) ≤ E₀ ^ 2 := by
  have hE_a : E a = E₀ := by
    rw [hE a, sub_self, mul_zero, sub_zero, intervalIntegral.integral_same, sub_zero]
  have hE_diff : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      E x - E y = M * (y - x) + ∫ s in x..y, C s := by
    intro x hx y hy
    have h1 : IntervalIntegrable C volume a x :=
      sub_intervalIntegrable hab.le hC_int ⟨le_rfl, hab.le⟩ hx
    have h2 : IntervalIntegrable C volume x y :=
      sub_intervalIntegrable hab.le hC_int hx hy
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    rw [hE x, hE y, ← hadd]
    ring
  have hE_anti : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → E y ≤ E x := by
    intro x hx y hy hxy
    have hd := hE_diff x hx y hy
    have hC_xy : 0 ≤ ∫ s in x..y, C s :=
      intervalIntegral.integral_nonneg hxy (fun s _ => hC_nn s)
    have hM_xy : 0 ≤ M * (y - x) := mul_nonneg hM.le (sub_nonneg.mpr hxy)
    linarith
  have hE_lower : ∀ x ∈ Set.Icc a b, M * (b - x) ≤ E x := by
    intro x hx
    have hd := hE_diff x hx b ⟨hab.le, le_rfl⟩
    have hC_xb : 0 ≤ ∫ s in x..b, C s :=
      intervalIntegral.integral_nonneg hx.2 (fun s _ => hC_nn s)
    linarith
  have hE_cont : ContinuousOn E (Set.Icc a b) := by
    have hprim_C : ContinuousOn (fun φ => ∫ s in a..φ, C s) (Set.Icc a b) := by
      have h0 := intervalIntegral.continuousOn_primitive_interval' hC_int Set.left_mem_uIcc
      rwa [Set.uIcc_of_le hab.le] at h0
    have hlin : ContinuousOn (fun φ => E₀ - M * (φ - a)) (Set.Icc a b) :=
      (continuous_const.sub (continuous_const.mul
        (continuous_id.sub continuous_const))).continuousOn
    have hE_eq : E = fun φ => (E₀ - M * (φ - a)) - ∫ s in a..φ, C s := funext hE
    rw [hE_eq]
    exact hlin.sub hprim_C
  have hg_sub_nn : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u ≤ v →
      0 ≤ ∫ s in u..v, g s := by
    intro u hu v hv huv
    have hg_uv : IntervalIntegrable g volume u v :=
      sub_intervalIntegrable hab.le hg_int hu hv
    have hae : (fun _ : ℝ => (0 : ℝ)) ≤ᵐ[volume.restrict (Set.Icc u v)] g := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hu.1 hv.2) le_rfl) hg_nn
    have h0 := intervalIntegral.integral_mono_ae_restrict huv intervalIntegrable_const hg_uv hae
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at h0
    exact h0
  have hstep : ∀ u v : ℝ, a ≤ u → u ≤ v → v < b →
      M ^ 2 * ((b - u) ^ 2 - (b - v) ^ 2 - (v - u) ^ 2) +
        (E v / E u) * K * (∫ s in u..v, g s) ≤ (E u) ^ 2 - (E v) ^ 2 := by
    intro u v hau huv hvb
    have hu_Icc : u ∈ Set.Icc a b := ⟨hau, huv.trans hvb.le⟩
    have hv_Icc : v ∈ Set.Icc a b := ⟨hau.trans huv, hvb.le⟩
    have hEv_lower : M * (b - v) ≤ E v := hE_lower v hv_Icc
    have hEv_pos : 0 < E v := lt_of_lt_of_le (mul_pos hM (sub_pos.mpr hvb)) hEv_lower
    have hG_uv : IntervalIntegrable g volume u v :=
      sub_intervalIntegrable hab.le hg_int hu_Icc hv_Icc
    have hC_uv : IntervalIntegrable C volume u v :=
      sub_intervalIntegrable hab.le hC_int hu_Icc hv_Icc
    have hC_uv_lower : (K / (2 * E u)) * (∫ s in u..v, g s) ≤ ∫ s in u..v, C s := by
      have hode_uv : (fun s => (K / (2 * E u)) * g s) ≤ᵐ[volume.restrict (Set.Icc u v)] C := by
        rw [← restrict_Ioo_eq_restrict_Icc]
        have hg_nn' := ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hau hvb.le) le_rfl) hg_nn
        have hode' := ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hau hvb.le) le_rfl) hode
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_nn', hode'] with s hs hgs hodes
        have hs_Icc : s ∈ Set.Icc a b := ⟨hau.trans hs.1.le, hs.2.le.trans hvb.le⟩
        have hs_lt_b : s < b := hs.2.trans hvb
        have hEs_pos : 0 < E s :=
          lt_of_lt_of_le (mul_pos hM (sub_pos.mpr hs_lt_b)) (hE_lower s hs_Icc)
        have hEs_le_Eu : E s ≤ E u := hE_anti u hu_Icc s hs_Icc hs.1.le
        have hinv : (2 * E u)⁻¹ ≤ (2 * E s)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith)
        have hKdiv : K / (2 * E u) ≤ K / (2 * E s) := by
          simp only [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hinv hK
        exact le_trans (mul_le_mul_of_nonneg_right hKdiv hgs) hodes
      have hint := intervalIntegral.integral_mono_ae_restrict huv
        (hG_uv.const_mul (K / (2 * E u))) hC_uv hode_uv
      rwa [intervalIntegral.integral_const_mul] at hint
    have hdiff_uv : E u - E v = M * (v - u) + ∫ s in u..v, C s := hE_diff u hu_Icc v hv_Icc
    have hsq_diff : 2 * E v * (E u - E v) ≤ (E u) ^ 2 - (E v) ^ 2 := by
      have : 0 ≤ (E u - E v) ^ 2 := sq_nonneg _
      linarith [show (E u) ^ 2 - (E v) ^ 2 - 2 * E v * (E u - E v) = (E u - E v) ^ 2 by ring]
    have hmul_step : 2 * E v * (M * (v - u) + (K / (2 * E u)) * (∫ s in u..v, g s)) ≤
        2 * E v * (E u - E v) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hterm1 : M ^ 2 * ((b - u) ^ 2 - (b - v) ^ 2 - (v - u) ^ 2) ≤
        2 * E v * (M * (v - u)) := by
      calc M ^ 2 * ((b - u) ^ 2 - (b - v) ^ 2 - (v - u) ^ 2)
          = (M * (b - v)) * (2 * M * (v - u)) := by ring
        _ ≤ E v * (2 * M * (v - u)) :=
            mul_le_mul_of_nonneg_right hEv_lower (mul_nonneg (by positivity) (sub_nonneg.mpr huv))
        _ = 2 * E v * (M * (v - u)) := by ring
    have hterm2 : 2 * E v * ((K / (2 * E u)) * (∫ s in u..v, g s)) =
        (E v / E u) * K * (∫ s in u..v, g s) := by
      calc 2 * E v * ((K / (2 * E u)) * (∫ s in u..v, g s))
          = ((2 : ℝ) * (2 : ℝ)⁻¹) * ((E v / E u) * K * (∫ s in u..v, g s)) := by
              simp only [div_eq_mul_inv, mul_inv_rev]; ring
        _ = (E v / E u) * K * (∫ s in u..v, g s) := by
              rw [mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    linarith
  have hT_bound : ∀ T ∈ Set.Ioo a b,
      M ^ 2 * ((b - a) ^ 2 - (b - T) ^ 2) + K * (∫ s in a..T, g s) ≤ E₀ ^ 2 := by
    intro T hT
    by_contra! hlt
    let I_T : ℝ := ∫ s in a..T, g s
    have hIT_nn : 0 ≤ I_T := hg_sub_nn a ⟨le_rfl, hab.le⟩ T ⟨hT.1.le, hT.2.le⟩ hT.1.le
    let η : ℝ := (M ^ 2 * ((b - a) ^ 2 - (b - T) ^ 2) + K * I_T) - E₀ ^ 2
    have hη : 0 < η := sub_pos.mpr hlt
    have hET_pos : 0 < E T :=
      lt_of_lt_of_le (mul_pos hM (sub_pos.mpr hT.2)) (hE_lower T ⟨hT.1.le, hT.2.le⟩)
    let δ : ℝ := (η / 3) / (K * I_T + 1)
    have hKIT1_pos : 0 < K * I_T + 1 := by positivity
    have hδ_pos : 0 < δ := div_pos (by positivity) hKIT1_pos
    have hδ_KIT : δ * (K * I_T) < η / 3 := by
      have h1 : δ * (K * I_T + 1) = η / 3 := div_mul_cancel₀ (η / 3) hKIT1_pos.ne'
      linarith
    have hUC : UniformContinuousOn E (Set.Icc a T) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (hE_cont.mono (Set.Icc_subset_Icc_right hT.2.le))
    obtain ⟨r, hr_pos, hr⟩ :=
      Metric.uniformContinuousOn_iff.mp hUC (δ * E T) (mul_pos hδ_pos hET_pos)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt
      (max 1 (max ((T - a) / r) (M ^ 2 * (T - a) ^ 2 / (η / 3))))
    have hN_gt1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one hN_gt1
    have hN_gt_r : (T - a) / r < (N : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN_gt
    have hN_gt_η : M ^ 2 * (T - a) ^ 2 / (η / 3) < (N : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN_gt
    let h : ℝ := (T - a) / (N : ℝ)
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hT.1) hN_pos
    have hh_lt_r : h < r := by
      have h1 : T - a < (N : ℝ) * r := (div_lt_iff₀ hr_pos).mp hN_gt_r
      dsimp only [h]
      rw [div_lt_iff₀ hN_pos]
      linarith
    have herr_N : M ^ 2 * (T - a) ^ 2 / (N : ℝ) < η / 3 := by
      have h1 : M ^ 2 * (T - a) ^ 2 < (N : ℝ) * (η / 3) :=
        (div_lt_iff₀ (by positivity : 0 < η / 3)).mp hN_gt_η
      rw [div_lt_iff₀ hN_pos]
      linarith
    let t : ℕ → ℝ := fun k => a + (k : ℝ) * h
    have ht0 : t 0 = a := by simp [t]
    have htN : t N = T := by
      dsimp only [t, h]
      rw [div_eq_mul_inv]
      calc a + (N : ℝ) * ((T - a) * (N : ℝ)⁻¹)
          = a + (T - a) * ((N : ℝ) * (N : ℝ)⁻¹) := by ring
        _ = T := by rw [mul_inv_cancel₀ hN_pos.ne']; ring
    have ht_bounds : ∀ k < N, a ≤ t k ∧ t k ≤ t (k + 1) ∧ t (k + 1) ≤ T ∧
        t (k + 1) - t k = h := by
      intro k hk
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hk)
      have ha_le : a ≤ t k := by
        dsimp only [t]
        have := mul_nonneg hk_nn hh_pos.le
        linarith
      have hdiff : t (k + 1) - t k = h := by
        dsimp only [t]; push_cast; ring
      have hle_succ : t k ≤ t (k + 1) := by linarith
      have hsucc_le_T : t (k + 1) ≤ T := by
        calc t (k + 1) = a + ((k + 1 : ℕ) : ℝ) * h := rfl
          _ ≤ a + (N : ℝ) * h := by
              have := mul_le_mul_of_nonneg_right hk_le hh_pos.le
              linarith
          _ = T := htN
      exact ⟨ha_le, hle_succ, hsucc_le_T, hdiff⟩
    let α : ℕ → ℝ := fun k => M ^ 2 * ((b - t k) ^ 2 - (b - t (k + 1)) ^ 2)
    let β : ℝ := M ^ 2 * h ^ 2
    let γ : ℕ → ℝ := fun k => ((1 - δ) * K) * (∫ s in t k..t (k + 1), g s)
    let rhs : ℕ → ℝ := fun k => (E (t k)) ^ 2 - (E (t (k + 1))) ^ 2
    have hsum_le : ∑ k ∈ Finset.range N, ((α k - β) + γ k) ≤
        ∑ k ∈ Finset.range N, rhs k := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hk_lt : k < N := Finset.mem_range.mp hk
      obtain ⟨ha_le, hle_succ, hsucc_le_T, hdiff⟩ := ht_bounds k hk_lt
      have htk_Icc_T : t k ∈ Set.Icc a T := ⟨ha_le, hle_succ.trans hsucc_le_T⟩
      have hts_Icc_T : t (k + 1) ∈ Set.Icc a T := ⟨ha_le.trans hle_succ, hsucc_le_T⟩
      have htk_Icc : t k ∈ Set.Icc a b := ⟨htk_Icc_T.1, htk_Icc_T.2.trans hT.2.le⟩
      have hts_Icc : t (k + 1) ∈ Set.Icc a b := ⟨hts_Icc_T.1, hts_Icc_T.2.trans hT.2.le⟩
      have hdist_t : dist (t k) (t (k + 1)) < r := by
        rw [Real.dist_eq, show t k - t (k + 1) = -h by linarith, abs_neg, abs_of_pos hh_pos]
        exact hh_lt_r
      have hdist_E : dist (E (t k)) (E (t (k + 1))) < δ * E T :=
        hr (t k) htk_Icc_T (t (k + 1)) hts_Icc_T hdist_t
      have hE_succ_le : E (t (k + 1)) ≤ E (t k) :=
        hE_anti (t k) htk_Icc (t (k + 1)) hts_Icc hle_succ
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hE_succ_le)] at hdist_E
      have hET_le_tk : E T ≤ E (t k) :=
        hE_anti (t k) htk_Icc T ⟨hT.1.le, hT.2.le⟩ htk_Icc_T.2
      have hEtk_pos : 0 < E (t k) := lt_of_lt_of_le hET_pos hET_le_tk
      have hδ_mul : δ * E T ≤ δ * E (t k) := mul_le_mul_of_nonneg_left hET_le_tk hδ_pos.le
      have hratio : 1 - δ ≤ E (t (k + 1)) / E (t k) :=
        (le_div_iff₀ hEtk_pos).mpr (by linarith)
      have hg_k_nn : 0 ≤ ∫ s in t k..t (k + 1), g s :=
        hg_sub_nn (t k) htk_Icc (t (k + 1)) hts_Icc hle_succ
      have hγ_le : γ k ≤ (E (t (k + 1)) / E (t k)) * K * (∫ s in t k..t (k + 1), g s) := by
        dsimp only [γ]
        have h1 : (1 - δ) * K ≤ (E (t (k + 1)) / E (t k)) * K :=
          mul_le_mul_of_nonneg_right hratio hK
        exact mul_le_mul_of_nonneg_right h1 hg_k_nn
      have hst := hstep (t k) (t (k + 1)) ha_le hle_succ (lt_of_le_of_lt hsucc_le_T hT.2)
      rw [hdiff] at hst
      have hαβ : α k - β = M ^ 2 * ((b - t k) ^ 2 - (b - t (k + 1)) ^ 2 - h ^ 2) := by
        dsimp only [α, β]; ring
      dsimp only [rhs]
      linarith
    have hrhs_sum : ∑ k ∈ Finset.range N, rhs k ≤ E₀ ^ 2 := by
      dsimp only [rhs]
      rw [sum_range_sub_rev (fun k => (E (t k)) ^ 2) N, ht0, hE_a, htN]
      have : 0 ≤ (E T) ^ 2 := sq_nonneg _
      linarith
    have hα_sum : ∑ k ∈ Finset.range N, α k = M ^ 2 * ((b - a) ^ 2 - (b - T) ^ 2) := by
      dsimp only [α]
      rw [← Finset.mul_sum, sum_range_sub_rev (fun k => (b - t k) ^ 2) N, ht0, htN]
    have hβ_sum : ∑ _k ∈ Finset.range N, β = M ^ 2 * (T - a) ^ 2 / (N : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp only [β, h]
      simp only [div_eq_mul_inv]
      calc (N : ℝ) * (M ^ 2 * ((T - a) * (N : ℝ)⁻¹) ^ 2)
          = ((N : ℝ) * (N : ℝ)⁻¹) * (M ^ 2 * (T - a) ^ 2 * (N : ℝ)⁻¹) := by ring
        _ = M ^ 2 * (T - a) ^ 2 * (N : ℝ)⁻¹ := by
            rw [mul_inv_cancel₀ hN_pos.ne', one_mul]
    have hγ_sum : ∑ k ∈ Finset.range N, γ k = ((1 - δ) * K) * I_T := by
      dsimp only [γ]
      rw [← Finset.mul_sum]
      have hadj : ∑ k ∈ Finset.range N, ∫ s in t k..t (k + 1), g s =
          ∫ s in t 0..t N, g s := by
        refine intervalIntegral.sum_integral_adjacent_intervals (fun k hk => ?_)
        obtain ⟨ha_le, hle_succ, hsucc_le_T, _⟩ := ht_bounds k hk
        exact sub_intervalIntegrable hab.le hg_int
          ⟨ha_le, (hle_succ.trans hsucc_le_T).trans hT.2.le⟩
          ⟨ha_le.trans hle_succ, hsucc_le_T.trans hT.2.le⟩
      rw [hadj, ht0, htN]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hα_sum, hβ_sum, hγ_sum] at hsum_le
    have hγ_expand : ((1 - δ) * K) * I_T = K * I_T - δ * (K * I_T) := by ring
    dsimp only [η] at herr_N hδ_KIT
    linarith
  let Φ : ℝ → ℝ := fun t => M ^ 2 * ((b - a) ^ 2 - (b - t) ^ 2) + K * (∫ s in a..t, g s)
  have hprim_g : ContinuousOn (fun t => ∫ s in a..t, g s) (Set.Icc a b) := by
    have h0 := intervalIntegral.continuousOn_primitive_interval' hg_int Set.left_mem_uIcc
    rwa [Set.uIcc_of_le hab.le] at h0
  have hpoly : ContinuousOn (fun t => M ^ 2 * ((b - a) ^ 2 - (b - t) ^ 2)) (Set.Icc a b) :=
    (continuous_const.mul (continuous_const.sub
      ((continuous_const.sub continuous_id).pow 2))).continuousOn
  have hΦ_cont : ContinuousOn Φ (Set.Icc a b) :=
    hpoly.add (continuousOn_const.mul hprim_g)
  have hΦb_le : Φ b ≤ E₀ ^ 2 := by
    by_contra! hlt
    let η : ℝ := Φ b - E₀ ^ 2
    have hη : 0 < η := sub_pos.mpr hlt
    obtain ⟨r, hr_pos, hr⟩ :=
      Metric.continuousOn_iff.mp hΦ_cont b ⟨hab.le, le_rfl⟩ (η / 2) (by positivity)
    let T : ℝ := max ((a + b) / 2) (b - r / 2)
    have ha_lt_T : a < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hT_lt_b : T < b := max_lt (by linarith) (by linarith)
    have hdist_Tb : dist T b < r := by
      have h1 : b - r / 2 ≤ T := le_max_right _ _
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hT_lt_b)]
      linarith
    have hdist_Φ : dist (Φ T) (Φ b) < η / 2 :=
      hr T ⟨ha_lt_T.le, hT_lt_b.le⟩ hdist_Tb
    rw [Real.dist_eq] at hdist_Φ
    obtain ⟨h1, _⟩ := abs_lt.mp hdist_Φ
    have hΦT_le : Φ T ≤ E₀ ^ 2 := hT_bound T ⟨ha_lt_T, hT_lt_b⟩
    dsimp only [η] at h1
    linarith
  have hΦb_eq : Φ b = (M * (b - a)) ^ 2 + K * (∫ s in a..b, g s) := by
    dsimp only [Φ]
    ring
  linarith

/-- **Theorem 3(1) (3D open-field variable-`G_open` energy–cooling law):**
With `u_n = 0` on `Σ_φ^closed` and `u_n ≥ 0` on `Σ_φ^open`, under Theorem 1 hypotheses and
`G_open(φ) > 0` a.e. with integrable `1 / G_open`, proves:
1. Pre-normalization dimensional inequality `(Mdot ΔΦ)² + (Λ₀ ΔΦ S_eff / (4π G M_p)) Mdot³ ≤ E_in²`.
2. Normalized cubic `y² + 2 Γ₀ S_eff y³ ≤ 1` when `E_in > 0`.
3. Strong-cooling suppression ceiling `Mdot ≤ (4π G M_p / (Λ₀ ΔΦ S_eff))^(1/3) E_in^(2/3)`. -/
theorem thm_3_part1_open_field_cubic (S : RocheShell) (F : SteadyFlow S)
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
  have _ := hG_pos
  have _ := hEin_nonneg
  have hSeff : 1 ≤ P.S_eff := one_le_S_eff S P hGopen_pos hSeff_int
  have hdPhi : 0 < S.dPhi := sub_pos.mpr S.hΦ
  let M : ℝ := 4 * Real.pi * S.G * S.M_p
  have hM : 0 < M := by
    dsimp only [M]
    have := Real.pi_pos; have := S.hG; have := S.hMp
    positivity
  have hIG_eq : ∫ φ in S.Φ₀..S.Φ_L, (P.G_open φ)⁻¹ = S.dPhi * P.S_eff / M := by
    unfold OpenFieldPartition.S_eff
    change ∫ φ in S.Φ₀..S.Φ_L, (P.G_open φ)⁻¹ =
      S.dPhi * ((M / S.dPhi) * ∫ φ in S.Φ₀..S.Φ_L, (P.G_open φ)⁻¹) / M
    calc ∫ φ in S.Φ₀..S.Φ_L, (P.G_open φ)⁻¹
        = (∫ φ in S.Φ₀..S.Φ_L, (P.G_open φ)⁻¹) * (M * M⁻¹) * (S.dPhi * (S.dPhi)⁻¹) := by
            rw [mul_inv_cancel₀ hM.ne', mul_inv_cancel₀ hdPhi.ne', mul_one, mul_one]
      _ = S.dPhi * ((M / S.dPhi) * ∫ φ in S.Φ₀..S.Φ_L, (P.G_open φ)⁻¹) / M := by
            simp only [div_eq_mul_inv]; ring
  have hPre : (F.Mdot * S.dPhi) ^ 2 +
      (Λ₀ * S.dPhi * P.S_eff / M) * F.Mdot ^ 3 ≤ F.E_in ^ 2 := by
    rcases eq_or_lt_of_le hMdot with hM0 | hMpos
    · rw [← hM0]
      have : 0 ≤ F.E_in ^ 2 := sq_nonneg _
      linarith
    · obtain ⟨hQ_int, hPXUV, hC_surf, hC_int⟩ := coarea_Q_C S F
      let E_hat : ℝ → ℝ := fun φ =>
        (F.E_in - F.Mdot * (φ - S.Φ₀)) - ∫ s in S.Φ₀..φ, F.C_tilde s
      have hEhat_eq : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L,
          E_hat φ = F.F_tot φ + ∫ s in φ..S.Φ_L, F.Q_tilde s := by
        intro φ hφ
        have hflux := (lemma_2_energy_flux S F hφ).2
        have hQ1 : IntervalIntegrable F.Q_tilde volume S.Φ₀ φ :=
          sub_intervalIntegrable S.hΦ.le hQ_int ⟨le_rfl, S.hΦ.le⟩ hφ
        have hQ2 : IntervalIntegrable F.Q_tilde volume φ S.Φ_L :=
          sub_intervalIntegrable S.hΦ.le hQ_int hφ ⟨S.hΦ.le, le_rfl⟩
        have hQsplit := intervalIntegral.integral_add_adjacent_intervals hQ1 hQ2
        have hEin_def : F.E_in = F.F_tot S.Φ₀ + ∫ s in S.Φ₀..S.Φ_L, F.Q_tilde s := by
          unfold SteadyFlow.E_in
          rw [hPXUV]
        dsimp only [E_hat]
        linarith
      have hEhat_L : 0 ≤ E_hat S.Φ_L := by
        rw [hEhat_eq S.Φ_L ⟨S.hΦ.le, le_rfl⟩, intervalIntegral.integral_same, add_zero]
        exact hH13
      have hFtot_le_Ehat : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L, F.F_tot φ ≤ E_hat φ := by
        intro φ hφ
        rw [hEhat_eq φ hφ]
        have hQ_nn : 0 ≤ ∫ s in φ..S.Φ_L, F.Q_tilde s :=
          intervalIntegral.integral_nonneg hφ.2 (fun s _ =>
            integral_nonneg (fun x => div_nonneg (F.hQ_nonneg x) (norm_nonneg _)))
        linarith
      have hC_nn : ∀ s, 0 ≤ F.C_tilde s := fun s =>
        integral_nonneg (fun x => div_nonneg (F.hΛ_nonneg x) (norm_nonneg _))
      have hEhat_pos_Ioo : ∀ φ ∈ Set.Ioo S.Φ₀ S.Φ_L, 0 < E_hat φ := by
        intro φ hφ
        have hφ_Icc : φ ∈ Set.Icc S.Φ₀ S.Φ_L := Set.Ioo_subset_Icc_self hφ
        have hC1 : IntervalIntegrable F.C_tilde volume S.Φ₀ φ :=
          sub_intervalIntegrable S.hΦ.le hC_int ⟨le_rfl, S.hΦ.le⟩ hφ_Icc
        have hC2 : IntervalIntegrable F.C_tilde volume φ S.Φ_L :=
          sub_intervalIntegrable S.hΦ.le hC_int hφ_Icc ⟨S.hΦ.le, le_rfl⟩
        have hCsplit := intervalIntegral.integral_add_adjacent_intervals hC1 hC2
        have hC_pos : 0 ≤ ∫ s in φ..S.Φ_L, F.C_tilde s :=
          intervalIntegral.integral_nonneg hφ.2.le (fun s _ => hC_nn s)
        have hdiff : E_hat φ - E_hat S.Φ_L =
            F.Mdot * (S.Φ_L - φ) + ∫ s in φ..S.Φ_L, F.C_tilde s := by
          dsimp only [E_hat]
          linarith
        have hM_term : 0 < F.Mdot * (S.Φ_L - φ) := mul_pos hMpos (sub_pos.mpr hφ.2)
        linarith
      have hg_nn : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)),
          0 ≤ (P.G_open φ)⁻¹ := by
        filter_upwards [hGopen_pos] with φ hpos
        exact inv_nonneg.mpr hpos.le
      have hode : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)),
          ((Λ₀ * F.Mdot ^ 3) / (2 * E_hat φ)) * (P.G_open φ)⁻¹ ≤ F.C_tilde φ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_surf_mem_dom S, S.ae_regular,
          hC_surf, hClosed, hOpen_nonneg, hH12, hGopen_pos] with
          φ hφ hdom_φ hreg_φ hC_surf_φ hClosed_φ hOpen_φ hNonadv_φ hGpos_φ
        have hφ_Icc : φ ∈ Set.Icc S.Φ₀ S.Φ_L := Set.Ioo_subset_Icc_self hφ
        have hsub : P.surf_open φ ⊆ S.surf φ := P.sub_surf φ hφ_Icc
        obtain ⟨hJm_surf, hMdot_open⟩ := Mdot_eq_open_integral S F P hφ_Icc hClosed_φ
        obtain ⟨hKin_open, hKin_le⟩ :=
          kin_open_le_two_F_tot S F P hφ_Icc hClosed_φ hOpen_φ hNonadv_φ
        let μ_φ : Measure Point3 := (S.σ φ).restrict (P.surf_open φ)
        let t : Point3 → ℝ := fun x => F.ρ x * F.u_n x
        let U : Point3 → ℝ := fun x => F.ρ x * (F.u_n x) ^ 3
        let V : Point3 → ℝ := fun x => Λ₀⁻¹ * (F.Λ_cool x / ‖grad3 S.Φ_eff x‖)
        let W : Point3 → ℝ := fun x => ‖grad3 S.Φ_eff x‖
        have ht_int : Integrable t μ_φ := hJm_surf.mono_set hsub
        have hU_int : Integrable U μ_φ := hKin_open
        have hV_int : Integrable V μ_φ := (hC_surf_φ.mono_set hsub).const_mul Λ₀⁻¹
        have hW_int : Integrable W μ_φ := (S.integrableOn_grad_Φ φ hφ_Icc).mono_set hsub
        have ht_nn : ∀ᵐ x ∂μ_φ, 0 ≤ t x := by
          filter_upwards [hOpen_φ] with x hun
          exact mul_nonneg (F.hρ_pos x).le hun
        have hU_nn : ∀ᵐ x ∂μ_φ, 0 ≤ U x := by
          filter_upwards [hOpen_φ] with x hun
          exact mul_nonneg (F.hρ_pos x).le (pow_nonneg hun 3)
        have hV_nn : ∀ᵐ x ∂μ_φ, 0 ≤ V x :=
          Eventually.of_forall (fun x =>
            mul_nonneg (inv_nonneg.mpr hΛ₀.le) (div_nonneg (F.hΛ_nonneg x) (norm_nonneg _)))
        have hW_nn : ∀ᵐ x ∂μ_φ, 0 ≤ W x :=
          Eventually.of_forall (fun _ => norm_nonneg _)
        have hdom_open : ∀ᵐ x ∂μ_φ, x ∈ S.dom :=
          ae_mono (Measure.restrict_mono hsub le_rfl) hdom_φ
        have hreg_open : ∀ᵐ x ∂μ_φ, grad3 S.Φ_eff x ≠ 0 :=
          ae_mono (Measure.restrict_mono hsub le_rfl) hreg_φ
        have hpoint : ∀ᵐ x ∂μ_φ, (t x) ^ 3 ≤ U x * V x * W x := by
          filter_upwards [hOpen_φ, hdom_open, hreg_open] with x hun hxdom hgrad
          have hρ2 : (F.ρ x) ^ 2 ≤ Λ₀⁻¹ * F.Λ_cool x := by
            calc (F.ρ x) ^ 2
                = Λ₀⁻¹ * (Λ₀ * (F.ρ x) ^ 2) := by rw [inv_mul_cancel_left₀ hΛ₀.ne']
              _ ≤ Λ₀⁻¹ * F.Λ_cool x :=
                  mul_le_mul_of_nonneg_left (hcool x hxdom) (inv_nonneg.mpr hΛ₀.le)
          have hU_x : 0 ≤ F.ρ x * (F.u_n x) ^ 3 :=
            mul_nonneg (F.hρ_pos x).le (pow_nonneg hun 3)
          have hnorm_ne : ‖grad3 S.Φ_eff x‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
          calc (t x) ^ 3
              = (F.ρ x * (F.u_n x) ^ 3) * (F.ρ x) ^ 2 := by dsimp only [t]; ring
            _ ≤ (F.ρ x * (F.u_n x) ^ 3) * (Λ₀⁻¹ * F.Λ_cool x) :=
                mul_le_mul_of_nonneg_left hρ2 hU_x
            _ = (F.ρ x * (F.u_n x) ^ 3) * (Λ₀⁻¹ * F.Λ_cool x) *
                  (‖grad3 S.Φ_eff x‖ * (‖grad3 S.Φ_eff x‖)⁻¹) := by
                rw [mul_inv_cancel₀ hnorm_ne, mul_one]
            _ = U x * V x * W x := by
                dsimp only [U, V, W]; rw [div_eq_mul_inv]; ring
        have hholder :=
          cube_integral_le_mul3 ht_int hU_int hV_int hW_int ht_nn hU_nn hV_nn hW_nn hpoint
        have hIt : ∫ x, t x ∂μ_φ = F.Mdot := hMdot_open.symm
        have hEhat_pos : 0 < E_hat φ := hEhat_pos_Ioo φ hφ
        have hIU_le : ∫ x, U x ∂μ_φ ≤ 2 * E_hat φ :=
          hKin_le.trans (mul_le_mul_of_nonneg_left (hFtot_le_Ehat φ hφ_Icc) zero_le_two)
        have hIV_nn : 0 ≤ ∫ x, V x ∂μ_φ := integral_nonneg_of_ae hV_nn
        have hIV_le : ∫ x, V x ∂μ_φ ≤ Λ₀⁻¹ * F.C_tilde φ := by
          dsimp only [V, μ_φ]
          rw [integral_const_mul]
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hΛ₀.le)
          unfold SteadyFlow.C_tilde
          exact setIntegral_mono_set hC_surf_φ
            (Eventually.of_forall (fun x => div_nonneg (F.hΛ_nonneg x) (norm_nonneg _)))
            hsub.eventuallySubset
        have hIW_eq : ∫ x, W x ∂μ_φ = P.G_open φ := rfl
        rw [hIt, hIW_eq] at hholder
        have hiuv : (∫ x, U x ∂μ_φ) * (∫ x, V x ∂μ_φ) ≤
            (2 * E_hat φ) * (Λ₀⁻¹ * F.C_tilde φ) :=
          mul_le_mul hIU_le hIV_le hIV_nn (by positivity)
        have hM3_le : F.Mdot ^ 3 ≤
            (2 * E_hat φ) * (Λ₀⁻¹ * F.C_tilde φ) * P.G_open φ :=
          hholder.trans (mul_le_mul_of_nonneg_right hiuv hGpos_φ.le)
        calc ((Λ₀ * F.Mdot ^ 3) / (2 * E_hat φ)) * (P.G_open φ)⁻¹
            = (Λ₀ * (2 * E_hat φ)⁻¹ * (P.G_open φ)⁻¹) * F.Mdot ^ 3 := by
                rw [div_eq_mul_inv]; ring
          _ ≤ (Λ₀ * (2 * E_hat φ)⁻¹ * (P.G_open φ)⁻¹) *
                ((2 * E_hat φ) * (Λ₀⁻¹ * F.C_tilde φ) * P.G_open φ) :=
                mul_le_mul_of_nonneg_left hM3_le (by positivity)
          _ = (Λ₀ * Λ₀⁻¹) * ((2 * E_hat φ) * (2 * E_hat φ)⁻¹) *
                (P.G_open φ * (P.G_open φ)⁻¹) * F.C_tilde φ := by ring
          _ = F.C_tilde φ := by
                have h2E_ne : 2 * E_hat φ ≠ 0 := (mul_pos zero_lt_two hEhat_pos).ne'
                rw [mul_inv_cancel₀ hΛ₀.ne', mul_inv_cancel₀ h2E_ne,
                  mul_inv_cancel₀ hGpos_φ.ne']
                ring
      have hconv := convex_partition_bound S.hΦ hMpos (by positivity : 0 ≤ Λ₀ * F.Mdot ^ 3)
        hC_nn hC_int hg_nn hSeff_int (fun _ => rfl) hEhat_L hode
      have hdPhi_def : S.Φ_L - S.Φ₀ = S.dPhi := rfl
      rw [hdPhi_def, hIG_eq] at hconv
      have hrew : (Λ₀ * F.Mdot ^ 3) * (S.dPhi * P.S_eff / M) =
          (Λ₀ * S.dPhi * P.S_eff / M) * F.Mdot ^ 3 := by
        simp only [div_eq_mul_inv]; ring
      linarith
  refine ⟨hSeff, hPre, fun hEin_pos => ?_⟩
  have hCub : F.dimY ^ 2 + 2 * F.gamma0 Λ₀ * P.S_eff * F.dimY ^ 3 ≤ 1 := by
    have hnorm_eq : (F.dimY ^ 2 + 2 * F.gamma0 Λ₀ * P.S_eff * F.dimY ^ 3) * F.E_in ^ 2 =
        (F.Mdot * S.dPhi) ^ 2 + (Λ₀ * S.dPhi * P.S_eff / M) * F.Mdot ^ 3 := by
      unfold SteadyFlow.dimY SteadyFlow.gamma0
      have h8 : 8 * Real.pi * S.G * S.M_p * S.dPhi ^ 2 = (2 : ℝ) * M * (S.dPhi * S.dPhi) := by
        dsimp only [M]; ring
      rw [h8]
      simp only [div_eq_mul_inv, mul_inv_rev]
      calc (((F.Mdot * S.dPhi * (F.E_in)⁻¹) ^ 2 +
            2 * (Λ₀ * F.E_in * ((S.dPhi)⁻¹ * (S.dPhi)⁻¹ * (M⁻¹ * (2 : ℝ)⁻¹))) * P.S_eff *
              (F.Mdot * S.dPhi * (F.E_in)⁻¹) ^ 3) * F.E_in ^ 2)
          = (F.Mdot * S.dPhi) ^ 2 * (F.E_in * (F.E_in)⁻¹) ^ 2 +
            (Λ₀ * S.dPhi * P.S_eff * M⁻¹) * F.Mdot ^ 3 *
              ((2 : ℝ) * (2 : ℝ)⁻¹) * (S.dPhi * (S.dPhi)⁻¹) ^ 2 *
              (F.E_in * (F.E_in)⁻¹) ^ 3 := by ring
        _ = (F.Mdot * S.dPhi) ^ 2 + (Λ₀ * S.dPhi * P.S_eff * M⁻¹) * F.Mdot ^ 3 := by
            rw [mul_inv_cancel₀ hEin_pos.ne', mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
              mul_inv_cancel₀ hdPhi.ne']
            ring
    have hmul_le : (F.dimY ^ 2 + 2 * F.gamma0 Λ₀ * P.S_eff * F.dimY ^ 3) * F.E_in ^ 2 ≤
        1 * F.E_in ^ 2 := by
      rw [hnorm_eq, one_mul]
      exact hPre
    exact le_of_mul_le_mul_right hmul_le (sq_pos_of_pos hEin_pos)
  have hCeil : F.Mdot ≤ (M / (Λ₀ * S.dPhi * P.S_eff)) ^ ((1 : ℝ) / 3) *
      F.E_in ^ ((2 : ℝ) / 3) := by
    have hSeff_pos : 0 < P.S_eff := lt_of_lt_of_le zero_lt_one hSeff
    let D_den : ℝ := Λ₀ * S.dPhi * P.S_eff
    have hD_den : 0 < D_den := by dsimp only [D_den]; positivity
    have hK_pos : 0 < M / D_den := div_pos hM hD_den
    have hdrop : (D_den / M) * F.Mdot ^ 3 ≤ F.E_in ^ 2 := by
      have : 0 ≤ (F.Mdot * S.dPhi) ^ 2 := sq_nonneg _
      dsimp only [D_den]
      linarith
    have hM3_le : F.Mdot ^ 3 ≤ (M / D_den) * F.E_in ^ 2 := by
      calc F.Mdot ^ 3
          = (M * M⁻¹) * (D_den * D_den⁻¹) * F.Mdot ^ 3 := by
              rw [mul_inv_cancel₀ hM.ne', mul_inv_cancel₀ hD_den.ne', one_mul, one_mul]
        _ = (M / D_den) * ((D_den / M) * F.Mdot ^ 3) := by
              simp only [div_eq_mul_inv]; ring
        _ ≤ (M / D_den) * F.E_in ^ 2 :=
              mul_le_mul_of_nonneg_left hdrop hK_pos.le
    let R : ℝ := (M / D_den) ^ ((1 : ℝ) / 3) * F.E_in ^ ((2 : ℝ) / 3)
    have hR_nn : 0 ≤ R :=
      mul_nonneg (Real.rpow_nonneg hK_pos.le _) (Real.rpow_nonneg hEin_pos.le _)
    have hR3 : R ^ 3 = (M / D_den) * F.E_in ^ 2 := by
      dsimp only [R]
      rw [mul_pow]
      have h1 : ((M / D_den) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = M / D_den := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le,
          show ((1 : ℝ) / 3) * (3 : ℕ) = (1 : ℝ) by norm_num, Real.rpow_one]
      have h2 : (F.E_in ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = F.E_in ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hEin_pos.le,
          show ((2 : ℝ) / 3) * (3 : ℕ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h1, h2]
    by_contra! hlt
    have hpos1 : 0 < F.Mdot - R := sub_pos.mpr hlt
    have hpos2 : 0 < F.Mdot ^ 2 + F.Mdot * R + R ^ 2 := by
      have : 0 < F.Mdot := lt_of_le_of_lt hR_nn hlt
      positivity
    have hpos3 : 0 < F.Mdot ^ 3 - R ^ 3 := by
      calc 0 < (F.Mdot - R) * (F.Mdot ^ 2 + F.Mdot * R + R ^ 2) := mul_pos hpos1 hpos2
        _ = F.Mdot ^ 3 - R ^ 3 := by ring
    linarith
  exact ⟨hCub, hCeil⟩

/-- **Corollary 1 / Theorem 1(4) (Additional rotating non-magnetized bound):**
Under Theorem 1 hypotheses with `Ω > 0` and positive enclosed volume,
`1 < S_rot` and `y² + 2 Γ₀ S_rot y³ ≤ 1`. -/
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
  let M : ℝ := 4 * Real.pi * S.G * S.M_p
  have hM : 0 < M := by
    dsimp only [M]
    have := Real.pi_pos; have := S.hG; have := S.hMp
    positivity
  have hGL : S.G_grav S.Φ_L = M - 2 * S.Ω ^ 2 * S.V_int S.Φ_L :=
    (lemma_1_gauss_law S ⟨S.hΦ.le, le_rfl⟩ S.ae_regular_endpoints.2).1
  have hdenom_pos : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L, 0 < M - 2 * S.Ω ^ 2 * S.V_int φ := by
    intro φ hφ
    have hV_le : S.V_int φ ≤ S.V_int S.Φ_L := V_int_mono S hφ.1 hφ.2 le_rfl
    have hΩ_le : 2 * S.Ω ^ 2 * S.V_int φ ≤ 2 * S.Ω ^ 2 * S.V_int S.Φ_L :=
      mul_le_mul_of_nonneg_left hV_le (by positivity)
    linarith
  let P : OpenFieldPartition S :=
    { surf_open := S.surf
      measurableSet_open := S.measurableSet_surf
      sub_surf := fun _ _ => Set.Subset.rfl }
  have hClosed : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)),
      ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ \ P.surf_open φ)), F.u_n x = 0 := by
    refine Eventually.of_forall (fun φ => ?_)
    dsimp only [P]
    rw [Set.sdiff_self]
    filter_upwards [ae_restrict_mem MeasurableSet.empty] with x hx
    exact False.elim ((Set.mem_empty_iff_false x).mp hx)
  have hGopen_ae : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)),
      P.G_open φ = M - 2 * S.Ω ^ 2 * S.V_int φ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, S.ae_regular] with φ hφ hreg
    exact (lemma_1_gauss_law S (Set.Ioo_subset_Icc_self hφ) hreg).1
  have hGopen_pos : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ S.Φ_L)), 0 < P.G_open φ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hGopen_ae] with φ hφ hGeq
    rw [hGeq]
    exact hdenom_pos φ (Set.Ioo_subset_Icc_self hφ)
  have hae_inv_uIoc : (fun φ => (M - 2 * S.Ω ^ 2 * S.V_int φ)⁻¹) =ᵐ[
      volume.restrict (Set.uIoc S.Φ₀ S.Φ_L)] (fun φ => (P.G_open φ)⁻¹) := by
    rw [Set.uIoc_of_le S.hΦ.le, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [hGopen_ae] with φ hGeq
    rw [hGeq]
  have hSeff_int : IntervalIntegrable (fun φ => (P.G_open φ)⁻¹) volume S.Φ₀ S.Φ_L :=
    hSrot_int.congr_ae hae_inv_uIoc
  have hSeff_eq_Srot : P.S_eff = S.S_rot := by
    unfold OpenFieldPartition.S_eff RocheShell.S_rot
    rw [intervalIntegral.integral_congr_ae_restrict hae_inv_uIoc]
  have hCub_P :=
    ((thm_3_part1_open_field_cubic S F P hΛ₀ hG_pos hMdot hEin.le hcool
      hClosed hH11 hH12 hH13 hGopen_pos hSeff_int).2.2 hEin).1
  rw [hSeff_eq_Srot] at hCub_P
  refine ⟨?_, hCub_P⟩
  have hex_φ₁ : ∃ φ₁ ∈ Set.Icc S.Φ₀ S.Φ_L, φ₁ < S.Φ_L ∧ 0 < S.V_int φ₁ := by
    rcases hV_pos with hV0 | hVL
    · exact ⟨S.Φ₀, ⟨le_rfl, S.hΦ.le⟩, S.hΦ, hV0⟩
    · by_cases hV0 : 0 < S.V_int S.Φ₀
      · exact ⟨S.Φ₀, ⟨le_rfl, S.hΦ.le⟩, S.hΦ, hV0⟩
      · have hV0_eq : S.V_int S.Φ₀ = 0 :=
          le_antisymm (not_lt.mp hV0) (S.V_int_nonneg S.Φ₀ ⟨le_rfl, S.hΦ.le⟩)
        have hdiff_L : S.V_int S.Φ_L - S.V_int S.Φ₀ =
            (volume (S.domBand S.Φ₀ S.Φ_L)).toReal :=
          S.V_int_diff le_rfl S.hΦ.le le_rfl
        have hvol_pos : 0 < (volume (S.domBand S.Φ₀ S.Φ_L)).toReal := by
          linarith
        have hvol_ne_zero : volume (S.domBand S.Φ₀ S.Φ_L) ≠ 0 := by
          intro h0
          rw [h0, ENNReal.toReal_zero] at hvol_pos
          exact lt_irrefl 0 hvol_pos
        let φn : ℕ → ℝ := fun n => S.Φ_L - S.dPhi / ((n : ℝ) + 2)
        have hφn_bounds : ∀ n : ℕ, S.Φ₀ < φn n ∧ φn n < S.Φ_L := by
          intro n
          have hdPhi : 0 < S.dPhi := sub_pos.mpr S.hΦ
          have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by
            have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            linarith
          have hdiv_pos : 0 < S.dPhi / ((n : ℝ) + 2) := div_pos hdPhi (by linarith)
          have hdiv_lt : S.dPhi / ((n : ℝ) + 2) < S.dPhi := by
            rw [div_lt_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) + 2)]
            calc S.dPhi = S.dPhi * 1 := (mul_one S.dPhi).symm
              _ < S.dPhi * ((n : ℝ) + 2) := mul_lt_mul_of_pos_left (by linarith) hdPhi
          dsimp only [φn, RocheShell.dPhi] at *
          constructor <;> linarith
        have hcover : S.domBand S.Φ₀ S.Φ_L ⊆ ⋃ n : ℕ, S.domBand S.Φ₀ (φn n) := by
          intro x hx
          rw [Set.mem_iUnion]
          have hε : 0 < S.Φ_L - S.Φ_eff x := sub_pos.mpr hx.2.2
          obtain ⟨n, hn⟩ := exists_nat_gt (S.dPhi / (S.Φ_L - S.Φ_eff x))
          refine ⟨n, hx.1, hx.2.1, ?_⟩
          have hn2 : S.dPhi / (S.Φ_L - S.Φ_eff x) < (n : ℝ) + 2 := by linarith
          have hlt1 : S.dPhi < ((n : ℝ) + 2) * (S.Φ_L - S.Φ_eff x) := by
            rwa [div_lt_iff₀ hε] at hn2
          have hlt2 : S.dPhi / ((n : ℝ) + 2) < S.Φ_L - S.Φ_eff x := by
            have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by
              have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              linarith
            rw [div_lt_iff₀ hn2_pos]
            linarith
          dsimp only [φn]
          linarith
        have hex_n : ∃ n : ℕ, volume (S.domBand S.Φ₀ (φn n)) ≠ 0 := by
          by_contra! hall
          have hunion_zero : volume (⋃ n : ℕ, S.domBand S.Φ₀ (φn n)) = 0 :=
            measure_iUnion_null hall
          exact hvol_ne_zero (measure_mono_null hcover hunion_zero)
        obtain ⟨n, hn_ne0⟩ := hex_n
        obtain ⟨hgt, hlt⟩ := hφn_bounds n
        have hn_top : volume (S.domBand S.Φ₀ (φn n)) ≠ ⊤ :=
          S.volume_band_ne_top le_rfl hgt.le hlt.le
        have htoReal_pos : 0 < (volume (S.domBand S.Φ₀ (φn n))).toReal :=
          ENNReal.toReal_pos hn_ne0 hn_top
        have hdiff_n : S.V_int (φn n) - S.V_int S.Φ₀ =
            (volume (S.domBand S.Φ₀ (φn n))).toReal :=
          S.V_int_diff le_rfl hgt.le hlt.le
        have hVn_pos : 0 < S.V_int (φn n) := by
          have hV0_nn := S.V_int_nonneg S.Φ₀ ⟨le_rfl, S.hΦ.le⟩
          linarith
        exact ⟨φn n, ⟨hgt.le, hlt.le⟩, hlt, hVn_pos⟩
  obtain ⟨φ₁, hφ₁_Icc, hφ₁_lt, hVφ₁_pos⟩ := hex_φ₁
  let g : ℝ → ℝ := fun φ => (M - 2 * S.Ω ^ 2 * S.V_int φ)⁻¹
  have hg_int1 : IntervalIntegrable g volume S.Φ₀ φ₁ :=
    sub_intervalIntegrable S.hΦ.le hSrot_int ⟨le_rfl, S.hΦ.le⟩ hφ₁_Icc
  have hg_int2 : IntervalIntegrable g volume φ₁ S.Φ_L :=
    sub_intervalIntegrable S.hΦ.le hSrot_int hφ₁_Icc ⟨S.hΦ.le, le_rfl⟩
  have hsplit : (∫ φ in S.Φ₀..φ₁, g φ) + (∫ φ in φ₁..S.Φ_L, g φ) = ∫ φ in S.Φ₀..S.Φ_L, g φ :=
    intervalIntegral.integral_add_adjacent_intervals hg_int1 hg_int2
  have hbound1 : (φ₁ - S.Φ₀) * M⁻¹ ≤ ∫ φ in S.Φ₀..φ₁, g φ := by
    have hmono : (∫ _ in S.Φ₀..φ₁, M⁻¹) ≤ ∫ φ in S.Φ₀..φ₁, g φ :=
      intervalIntegral.integral_mono_on hφ₁_Icc.1 intervalIntegrable_const hg_int1
        (fun φ hφ => by
          dsimp only [g]
          have hφ_all : φ ∈ Set.Icc S.Φ₀ S.Φ_L := ⟨hφ.1, hφ.2.trans hφ₁_Icc.2⟩
          have hV_nn : 0 ≤ S.V_int φ := S.V_int_nonneg φ hφ_all
          have hΩ_nn : 0 ≤ 2 * S.Ω ^ 2 * S.V_int φ := by positivity
          exact inv_anti₀ (hdenom_pos φ hφ_all) (by linarith))
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hmono
  let c₁ : ℝ := (M - 2 * S.Ω ^ 2 * S.V_int φ₁)⁻¹
  have hc₁_gt : M⁻¹ < c₁ := by
    dsimp only [c₁]
    have hΩ_pos2 : 0 < 2 * S.Ω ^ 2 * S.V_int φ₁ := by positivity
    exact inv_strictAnti₀ (hdenom_pos φ₁ hφ₁_Icc) (by linarith)
  have hbound2 : (S.Φ_L - φ₁) * c₁ ≤ ∫ φ in φ₁..S.Φ_L, g φ := by
    have hmono : (∫ _ in φ₁..S.Φ_L, c₁) ≤ ∫ φ in φ₁..S.Φ_L, g φ :=
      intervalIntegral.integral_mono_on hφ₁_lt.le intervalIntegrable_const hg_int2
        (fun φ hφ => by
          dsimp only [c₁, g]
          have hφ_all : φ ∈ Set.Icc S.Φ₀ S.Φ_L := ⟨hφ₁_Icc.1.trans hφ.1, hφ.2⟩
          have hV_mono : S.V_int φ₁ ≤ S.V_int φ := V_int_mono S hφ₁_Icc.1 hφ.1 hφ.2
          have hΩ_le : 2 * S.Ω ^ 2 * S.V_int φ₁ ≤ 2 * S.Ω ^ 2 * S.V_int φ :=
            mul_le_mul_of_nonneg_left hV_mono (by positivity)
          exact inv_anti₀ (hdenom_pos φ hφ_all) (by linarith))
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hstrict : S.dPhi * M⁻¹ < ∫ φ in S.Φ₀..S.Φ_L, g φ := by
    have h2_strict : (S.Φ_L - φ₁) * M⁻¹ < (S.Φ_L - φ₁) * c₁ :=
      mul_lt_mul_of_pos_left hc₁_gt (sub_pos.mpr hφ₁_lt)
    have hdPhi_eq : S.dPhi * M⁻¹ = (φ₁ - S.Φ₀) * M⁻¹ + (S.Φ_L - φ₁) * M⁻¹ := by
      unfold RocheShell.dPhi; ring
    linarith
  unfold RocheShell.S_rot
  change 1 < (M / S.dPhi) * ∫ φ in S.Φ₀..S.Φ_L, g φ
  have hdPhi : 0 < S.dPhi := sub_pos.mpr S.hΦ
  calc (1 : ℝ)
      = (M * M⁻¹) * (S.dPhi * (S.dPhi)⁻¹) := by
          rw [mul_inv_cancel₀ hM.ne', mul_inv_cancel₀ hdPhi.ne', mul_one]
    _ = (M / S.dPhi) * (S.dPhi * M⁻¹) := by
          rw [div_eq_mul_inv]; ring
    _ < (M / S.dPhi) * (∫ φ in S.Φ₀..S.Φ_L, g φ) :=
          mul_lt_mul_of_pos_left hstrict (div_pos hM hdPhi)

/-- **Theorem 3(2) (3D open-field arbitrary-recirculation recombination law):**
Under `u_n = 0` on `Σ_φ^closed`, `Λ_cool ≥ Λ₀ ρ²`, `Mdot ≥ 0`, `F_tot(Φ_L) ≥ 0`, and open-region
rms speed bound `∫_{Σ_φ^open} u_n² |∇Φ_eff| dS ≤ G_open(φ) u_max²` (`u_max > 0`), proves
`Mdot ΔΦ + (Λ₀ ΔΦ S_eff / (4π G M_p u_max²)) Mdot² ≤ E_in` and the `S_eff^(-1/2)` ceiling ratio. -/
theorem thm_3_part2_open_field_recomb (S : RocheShell) (F : SteadyFlow S)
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
  have _ := hG_pos
  have hSeff : 1 ≤ P.S_eff := one_le_S_eff S P hGopen_pos hSeff_int
  have hdPhi : 0 < S.dPhi := sub_pos.mpr S.hΦ
  let M : ℝ := 4 * Real.pi * S.G * S.M_p
  have hM : 0 < M := by
    dsimp only [M]
    have := Real.pi_pos; have := S.hG; have := S.hMp
    positivity
  obtain ⟨_, hPXUV, hC_surf, hC_int⟩ := coarea_Q_C S F
  have hEnergy_L : F.Mdot * S.dPhi + ∫ φ in S.Φ₀..S.Φ_L, F.C_tilde φ ≤ F.E_in := by
    have hflux := (lemma_2_energy_flux S F ⟨S.hΦ.le, le_rfl⟩).2
    unfold SteadyFlow.E_in RocheShell.dPhi
    rw [hPXUV]
    linarith
  have hae_C : (fun φ => ((Λ₀ * F.Mdot ^ 2) / u_max ^ 2) * (P.G_open φ)⁻¹) ≤ᵐ[
      volume.restrict (Set.Icc S.Φ₀ S.Φ_L)] F.C_tilde := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_surf_mem_dom S, S.ae_regular,
      hC_surf, hClosed, hUnSq_open, hGopen_pos] with
      φ hφ hdom_φ hreg_φ hC_surf_φ hClosed_φ hUnSq_φ hGpos_φ
    have hφ_Icc : φ ∈ Set.Icc S.Φ₀ S.Φ_L := Set.Ioo_subset_Icc_self hφ
    have hsub : P.surf_open φ ⊆ S.surf φ := P.sub_surf φ hφ_Icc
    obtain ⟨hJm_surf, hMdot_open⟩ := Mdot_eq_open_integral S F P hφ_Icc hClosed_φ
    let μ_φ : Measure Point3 := (S.σ φ).restrict (P.surf_open φ)
    let s : Point3 → ℝ := fun x => F.ρ x * F.u_n x
    let V : Point3 → ℝ := fun x => Λ₀⁻¹ * (F.Λ_cool x / ‖grad3 S.Φ_eff x‖)
    let Z : Point3 → ℝ := fun x => (F.u_n x) ^ 2 * ‖grad3 S.Φ_eff x‖
    have hs_int : Integrable s μ_φ := hJm_surf.mono_set hsub
    have hV_int : Integrable V μ_φ := (hC_surf_φ.mono_set hsub).const_mul Λ₀⁻¹
    have hZ_int : Integrable Z μ_φ := hUnSq_φ.1
    have hIs_eq : ∫ x, s x ∂μ_φ = F.Mdot := hMdot_open.symm
    have hIs_nn : 0 ≤ ∫ x, s x ∂μ_φ := by rw [hIs_eq]; exact hMdot
    have hV_nn : ∀ᵐ x ∂μ_φ, 0 ≤ V x :=
      Eventually.of_forall (fun x =>
        mul_nonneg (inv_nonneg.mpr hΛ₀.le) (div_nonneg (F.hΛ_nonneg x) (norm_nonneg _)))
    have hZ_nn : ∀ᵐ x ∂μ_φ, 0 ≤ Z x :=
      Eventually.of_forall (fun x => mul_nonneg (sq_nonneg _) (norm_nonneg _))
    have hdom_open : ∀ᵐ x ∂μ_φ, x ∈ S.dom :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hdom_φ
    have hreg_open : ∀ᵐ x ∂μ_φ, grad3 S.Φ_eff x ≠ 0 :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hreg_φ
    have hpoint : ∀ᵐ x ∂μ_φ, (s x) ^ 2 ≤ V x * Z x := by
      filter_upwards [hdom_open, hreg_open] with x hxdom hgrad
      have hρ2 : (F.ρ x) ^ 2 ≤ Λ₀⁻¹ * F.Λ_cool x := by
        calc (F.ρ x) ^ 2
            = Λ₀⁻¹ * (Λ₀ * (F.ρ x) ^ 2) := by rw [inv_mul_cancel_left₀ hΛ₀.ne']
          _ ≤ Λ₀⁻¹ * F.Λ_cool x :=
              mul_le_mul_of_nonneg_left (hcool x hxdom) (inv_nonneg.mpr hΛ₀.le)
      have hnorm_ne : ‖grad3 S.Φ_eff x‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
      calc (s x) ^ 2
          = (F.ρ x) ^ 2 * (F.u_n x) ^ 2 := by dsimp only [s]; ring
        _ ≤ (Λ₀⁻¹ * F.Λ_cool x) * (F.u_n x) ^ 2 :=
            mul_le_mul_of_nonneg_right hρ2 (sq_nonneg _)
        _ = (Λ₀⁻¹ * F.Λ_cool x) * (F.u_n x) ^ 2 *
              (‖grad3 S.Φ_eff x‖ * (‖grad3 S.Φ_eff x‖)⁻¹) := by
            rw [mul_inv_cancel₀ hnorm_ne, mul_one]
        _ = V x * Z x := by
            dsimp only [V, Z]; rw [div_eq_mul_inv]; ring
    have hcs := sq_integral_le_mul2 hs_int hV_int hZ_int hIs_nn hV_nn hZ_nn hpoint
    rw [hIs_eq] at hcs
    have hIV_le : ∫ x, V x ∂μ_φ ≤ Λ₀⁻¹ * F.C_tilde φ := by
      dsimp only [V, μ_φ]
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hΛ₀.le)
      unfold SteadyFlow.C_tilde
      exact setIntegral_mono_set hC_surf_φ
        (Eventually.of_forall (fun x => div_nonneg (F.hΛ_nonneg x) (norm_nonneg _)))
        hsub.eventuallySubset
    have hIZ_nn : 0 ≤ ∫ x, Z x ∂μ_φ := integral_nonneg_of_ae hZ_nn
    have hCtilde_nn : 0 ≤ F.C_tilde φ :=
      integral_nonneg (fun x => div_nonneg (F.hΛ_nonneg x) (norm_nonneg _))
    have hM2_le : F.Mdot ^ 2 ≤ (Λ₀⁻¹ * F.C_tilde φ) * (P.G_open φ * u_max ^ 2) :=
      hcs.trans (mul_le_mul hIV_le hUnSq_φ.2 hIZ_nn (by positivity))
    calc ((Λ₀ * F.Mdot ^ 2) / u_max ^ 2) * (P.G_open φ)⁻¹
        = (Λ₀ * (u_max ^ 2)⁻¹ * (P.G_open φ)⁻¹) * F.Mdot ^ 2 := by
            rw [div_eq_mul_inv]; ring
      _ ≤ (Λ₀ * (u_max ^ 2)⁻¹ * (P.G_open φ)⁻¹) *
            ((Λ₀⁻¹ * F.C_tilde φ) * (P.G_open φ * u_max ^ 2)) :=
            mul_le_mul_of_nonneg_left hM2_le (by positivity)
      _ = (Λ₀ * Λ₀⁻¹) * (u_max ^ 2 * (u_max ^ 2)⁻¹) *
            (P.G_open φ * (P.G_open φ)⁻¹) * F.C_tilde φ := by ring
      _ = F.C_tilde φ := by
            have humax2_ne : u_max ^ 2 ≠ 0 := (sq_pos_of_pos humax).ne'
            rw [mul_inv_cancel₀ hΛ₀.ne', mul_inv_cancel₀ humax2_ne,
              mul_inv_cancel₀ hGpos_φ.ne']
            ring
  have hint_C := intervalIntegral.integral_mono_ae_restrict S.hΦ.le
    (hSeff_int.const_mul ((Λ₀ * F.Mdot ^ 2) / u_max ^ 2)) hC_int hae_C
  rw [intervalIntegral.integral_const_mul] at hint_C
  have hIG_eq : ∫ φ in S.Φ₀..S.Φ_L, (P.G_open φ)⁻¹ = S.dPhi * P.S_eff / M := by
    unfold OpenFieldPartition.S_eff
    change ∫ φ in S.Φ₀..S.Φ_L, (P.G_open φ)⁻¹ =
      S.dPhi * ((M / S.dPhi) * ∫ φ in S.Φ₀..S.Φ_L, (P.G_open φ)⁻¹) / M
    calc ∫ φ in S.Φ₀..S.Φ_L, (P.G_open φ)⁻¹
        = (∫ φ in S.Φ₀..S.Φ_L, (P.G_open φ)⁻¹) * (M * M⁻¹) * (S.dPhi * (S.dPhi)⁻¹) := by
            rw [mul_inv_cancel₀ hM.ne', mul_inv_cancel₀ hdPhi.ne', mul_one, mul_one]
      _ = S.dPhi * ((M / S.dPhi) * ∫ φ in S.Φ₀..S.Φ_L, (P.G_open φ)⁻¹) / M := by
            simp only [div_eq_mul_inv]; ring
  rw [hIG_eq] at hint_C
  have hterm_eq : ((Λ₀ * F.Mdot ^ 2) / u_max ^ 2) * (S.dPhi * P.S_eff / M) =
      (Λ₀ * S.dPhi * P.S_eff / (M * u_max ^ 2)) * F.Mdot ^ 2 := by
    simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have hPart1 : F.Mdot * S.dPhi +
      (Λ₀ * S.dPhi * P.S_eff / (M * u_max ^ 2)) * F.Mdot ^ 2 ≤ F.E_in := by
    linarith
  refine ⟨hPart1, fun hEin_pos => ?_⟩
  have hSeff_pos : 0 < P.S_eff := lt_of_lt_of_le zero_lt_one hSeff
  let A_num : ℝ := M * u_max ^ 2
  let B_den : ℝ := Λ₀ * S.dPhi
  have hA_num : 0 < A_num := by dsimp only [A_num]; positivity
  have hB_den : 0 < B_den := by dsimp only [B_den]; positivity
  have hdrop : ((B_den * P.S_eff) / A_num) * F.Mdot ^ 2 ≤ F.E_in := by
    have : 0 ≤ F.Mdot * S.dPhi := mul_nonneg hMdot hdPhi.le
    dsimp only [A_num, B_den]
    linarith
  have hM2_bound : F.Mdot ^ 2 ≤ (P.S_eff)⁻¹ * (A_num / B_den) * F.E_in := by
    calc F.Mdot ^ 2
        = (P.S_eff * (P.S_eff)⁻¹) * (A_num * A_num⁻¹) * (B_den * B_den⁻¹) * F.Mdot ^ 2 := by
            rw [mul_inv_cancel₀ hSeff_pos.ne', mul_inv_cancel₀ hA_num.ne',
              mul_inv_cancel₀ hB_den.ne']
            ring
      _ = ((P.S_eff)⁻¹ * (A_num / B_den)) * (((B_den * P.S_eff) / A_num) * F.Mdot ^ 2) := by
            simp only [div_eq_mul_inv]; ring
      _ ≤ ((P.S_eff)⁻¹ * (A_num / B_den)) * F.E_in :=
            mul_le_mul_of_nonneg_left hdrop (by positivity)
      _ = (P.S_eff)⁻¹ * (A_num / B_den) * F.E_in := by ring
  let R : ℝ := P.S_eff ^ (-(1 : ℝ) / 2) * Real.sqrt (A_num / B_den) * Real.sqrt F.E_in
  have hR_nn : 0 ≤ R :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hSeff_pos.le _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hR2 : R ^ 2 = (P.S_eff)⁻¹ * (A_num / B_den) * F.E_in := by
    dsimp only [R]
    rw [mul_pow, mul_pow]
    have h1 : (P.S_eff ^ (-(1 : ℝ) / 2)) ^ (2 : ℕ) = (P.S_eff)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hSeff_pos.le,
        show (-(1 : ℝ) / 2) * (2 : ℕ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    have h2 : (Real.sqrt (A_num / B_den)) ^ 2 = A_num / B_den :=
      Real.sq_sqrt (div_nonneg hA_num.le hB_den.le)
    have h3 : (Real.sqrt F.E_in) ^ 2 = F.E_in :=
      Real.sq_sqrt hEin_pos.le
    rw [h1, h2, h3]
  by_contra! hlt
  have hpos1 : 0 < F.Mdot - R := sub_pos.mpr hlt
  have hpos2 : 0 < F.Mdot + R := by
    have : 0 < F.Mdot := lt_of_le_of_lt hR_nn hlt
    linarith
  have hpos3 : 0 < F.Mdot ^ 2 - R ^ 2 := by
    calc 0 < (F.Mdot - R) * (F.Mdot + R) := mul_pos hpos1 hpos2
      _ = F.Mdot ^ 2 - R ^ 2 := by ring
  linarith

end AtmosphericEscape.Proofs

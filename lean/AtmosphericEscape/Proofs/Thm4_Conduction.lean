-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AtmosphericEscape.Defs.Basic
public import AtmosphericEscape.Proofs.Core
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Theorem 4: 3D Harmonic-Equipotential Thermal-Conduction Identity and Entropy Floor

Proves:
- `shift_invariant_green_identity`: Shift-invariant Green's first identity on nested Roche
  subshells `𝒟_m = {Φ₀ < Φ_eff < Φ_m}` (derived from `S.gauss_green_band` and `ConductionState`).
- `thm_4_part1_conduction_identity`: Potential-averaged downward conduction identity for
  all `Ω ≥ 0` and non-rotating specialization `Ω = 0` (given `RocheShell`, `ConductionState`,
  `hreg_m`, `hG0_pos`, and `hGm_pos`).
- `thm_4_part1_hydrostatic_heating`: Necessary 3D hydrostatic heating condition requiring the
  outer-boundary sign condition `F_nonadv(Φ_L) ≥ 0` and trace/interval integrability.
- `thm_4_part2_entropy_floor`: Potential Dirichlet energy `I_Φ` (deriving `0 < I_Φ` from the
  stated `RocheShell`, `ConductionState`, `hreg_m`, `hG0_pos`, `hGm_pos`, and `Φ_eff` regularity)
  and conductive entropy-production floor with a.e. proportional-gradient equality iff.
- `thm_4_part3_spitzer_and_power_law`: Spitzer (`κ = κ₀ T^(5/2)`) and general power-law
  (`κ = κ₀ T^p`) closed forms for `K(T)` and `Ψ(T)` for `κ₀, p, T₀, T_m > 0`.
-/

@[expose] public section

namespace AtmosphericEscape.Proofs

open MeasureTheory Filter Topology AtmosphericEscape.Examples

/-- Product rule for `div3 (fun y => a y • v y)` on an open set `U`. -/
private lemma div3_smul {a : Point3 → ℝ} {v : Point3 → Point3} {U : Set Point3}
    (hU : IsOpen U) (ha : ContDiffOn ℝ 1 a U) (hv : ContDiffOn ℝ 1 v U) {x : Point3} (hx : x ∈ U) :
    div3 (fun y => a y • v y) x = inner ℝ (grad3 a x) (v x) + a x * div3 v x := by
  have ha_diff : DifferentiableAt ℝ a x :=
    (ha.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)
  have hv_diff : DifferentiableAt ℝ v x :=
    (hv.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)
  have hterm : ∀ i : Fin 3,
      partial3 i (fun y => (a y • v y) i) x =
        partial3 i a x * v x i + a x * partial3 i (fun y => v y i) x := by
    intro i
    have hvi_diff : DifferentiableAt ℝ (fun y => v y i) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt).comp x hv_diff
    have hmul : HasFDerivAt (fun y => a y * v y i)
        (a x • fderiv ℝ (fun y => v y i) x + (v x i) • fderiv ℝ a x) x :=
      ha_diff.hasFDerivAt.mul hvi_diff.hasFDerivAt
    have hfun : (fun y => (a y • v y) i) = fun y => a y * v y i := rfl
    unfold partial3
    rw [hfun, hmul.fderiv]
    simp [smul_eq_mul]
    ring
  unfold div3
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [grad3, RCLike.inner_apply, conj_trivial]
  change partial3 i a x * v x i = v x i * partial3 i a x
  ring

/-- Chain rule for `grad3 (F ∘ T)` when `F : ℝ → ℝ` has derivative `F'` on `(0, ∞)` and `T` is `C¹`
with `T > 0`. -/
private lemma grad3_comp {F F' : ℝ → ℝ} {T : Point3 → ℝ} {U : Set Point3}
    (hU : IsOpen U) (hT_cd : ContDiffOn ℝ 1 T U)
    (hF_deriv : ∀ t > 0, HasDerivAt F (F' t) t)
    {x : Point3} (hx : x ∈ U) (hTx : 0 < T x) :
    grad3 (fun y => F (T y)) x = F' (T x) • grad3 T x := by
  have hT_diff : DifferentiableAt ℝ T x :=
    (hT_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)
  have hcomp : HasFDerivAt (fun y => F (T y)) (F' (T x) • fderiv ℝ T x) x := by
    have h0 := (hF_deriv (T x) hTx).hasFDerivAt.comp x hT_diff.hasFDerivAt
    have heq : ContinuousLinearMap.toSpanSingleton ℝ (F' (T x)) ∘SL fderiv ℝ T x =
        F' (T x) • fderiv ℝ T x := by
      ext v
      simp [mul_comm]
    rw [heq] at h0
    exact h0
  ext i
  simp only [grad3, partial3, PiLp.smul_apply, smul_eq_mul]
  change (fderiv ℝ (fun y => F (T y)) x) (e3 i) = F' (T x) * (fderiv ℝ T x) (e3 i)
  rw [hcomp.fderiv]
  simp [smul_eq_mul]

/-- **Shift-invariant Green's identity (Theorem 4, Proof Step 1, Eq. (36)):**
For any `g ∈ C¹(𝒟_m) ∩ C⁰(cl 𝒟_m)` with integrable volume and boundary terms,
`∫_{𝒟_m} ⟨∇g, ∇Φ_eff⟩ = G_grav(Φ_m)(ḡ(Φ_m) - ḡ(Φ₀)) + 2 Ω² ∫_{𝒟_m} (g - ḡ(Φ₀))`. -/
theorem shift_invariant_green_identity (S : RocheShell) {Φ_m : ℝ}
    (hΦm_gt : S.Φ₀ < Φ_m) (hΦm_le : Φ_m ≤ S.Φ_L)
    (hreg_m : ∀ᵐ x ∂((S.σ Φ_m).restrict (S.surf Φ_m)), grad3 S.Φ_eff x ≠ 0)
    (hG0_pos : 0 < S.G_grav S.Φ₀) (_hGm_pos : 0 < S.G_grav Φ_m)
    (g : Point3 → ℝ)
    (hg_cd : ContDiffOn ℝ 1 g (S.domBand S.Φ₀ Φ_m))
    (hg_cont : ContinuousOn g (closure (S.domBand S.Φ₀ Φ_m)))
    (hGrad_dot_int : IntegrableOn (fun x => inner ℝ (grad3 g x) (grad3 S.Φ_eff x))
      (S.domBand S.Φ₀ Φ_m) volume)
    (hg_int : IntegrableOn g (S.domBand S.Φ₀ Φ_m) volume)
    (hg_surf0 : IntegrableOn (fun x => g x * ‖grad3 S.Φ_eff x‖) (S.surf S.Φ₀) (S.σ S.Φ₀))
    (hg_surfm : IntegrableOn (fun x => g x * ‖grad3 S.Φ_eff x‖) (S.surf Φ_m) (S.σ Φ_m)) :
    ∫ x in S.domBand S.Φ₀ Φ_m, inner ℝ (grad3 g x) (grad3 S.Φ_eff x) =
      S.G_grav Φ_m * (S.surfAvg g Φ_m - S.surfAvg g S.Φ₀) +
        2 * S.Ω ^ 2 * ∫ x in S.domBand S.Φ₀ Φ_m, (g x - S.surfAvg g S.Φ₀) := by
  set c := S.surfAvg g S.Φ₀ with hc_def
  let F : Point3 → Point3 := fun y => (g y - c) • grad3 S.Φ_eff y
  have hsub : S.domBand S.Φ₀ Φ_m ⊆ S.dom := domBand_subset_dom S S.Φ₀ Φ_m
  have hopen : IsOpen (S.domBand S.Φ₀ Φ_m) := isOpen_domBand S S.Φ₀ Φ_m
  have hgrad_cd : ContDiffOn ℝ 1 (grad3 S.Φ_eff) (S.domBand S.Φ₀ Φ_m) :=
    (contDiffOn_grad3_of_two S.isOpen_dom S.contDiff_Φ).mono hsub
  have hF_cd : ContDiffOn ℝ 1 F (S.domBand S.Φ₀ Φ_m) :=
    (hg_cd.sub contDiffOn_const).smul hgrad_cd
  have hF_cont : ContinuousOn F (closure (S.domBand S.Φ₀ Φ_m)) :=
    (hg_cont.sub continuousOn_const).smul (S.continuousOn_grad_Φ.mono (closure_mono hsub))
  have hdiv_eq : ∀ x ∈ S.domBand S.Φ₀ Φ_m,
      div3 F x = inner ℝ (grad3 g x) (grad3 S.Φ_eff x) - 2 * S.Ω ^ 2 * (g x - c) := by
    intro x hx
    have hd := div3_smul hopen (hg_cd.sub (contDiffOn_const (c := c))) hgrad_cd hx
    have hgrad_sub : grad3 (fun y => g y - c) x = grad3 g x := by
      ext i
      unfold grad3 partial3
      have h1 : fderiv ℝ (fun y => g y - c) x = fderiv ℝ g x := by
        have hdiff : DifferentiableAt ℝ g x :=
          (hg_cd.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hx)
        simpa using (hdiff.hasFDerivAt.sub_const c).fderiv
      change fderiv ℝ (fun y => g y - c) x (e3 i) = fderiv ℝ g x (e3 i)
      rw [h1]
    rw [hd, hgrad_sub, div3_grad3, S.laplacian_Φ x hx.1]
    ring
  have hfin : volume (S.domBand S.Φ₀ Φ_m) ≠ ⊤ := S.volume_band_ne_top le_rfl hΦm_gt.le hΦm_le
  have hgc_int : IntegrableOn (fun x => g x - c) (S.domBand S.Φ₀ Φ_m) volume :=
    hg_int.sub (integrableOn_const (C := c) (hs := hfin))
  have hdiv_int : IntegrableOn (div3 F) (S.domBand S.Φ₀ Φ_m) volume :=
    (hGrad_dot_int.sub (hgc_int.const_mul (2 * S.Ω ^ 2))).congr_fun
      (fun x hx => (hdiv_eq x hx).symm) hopen.measurableSet
  have hsurf_eval : ∀ ψ ∈ Set.Icc S.Φ₀ S.Φ_L,
      (∀ᵐ x ∂((S.σ ψ).restrict (S.surf ψ)), grad3 S.Φ_eff x ≠ 0) →
      IntegrableOn (fun x => g x * ‖grad3 S.Φ_eff x‖) (S.surf ψ) (S.σ ψ) →
      IntegrableOn (fun x => inner ℝ (F x) (outwardNormal S.Φ_eff x)) (S.surf ψ) (S.σ ψ) ∧
      (∫ x in S.surf ψ, inner ℝ (F x) (outwardNormal S.Φ_eff x) ∂(S.σ ψ)) =
        (∫ x in S.surf ψ, g x * ‖grad3 S.Φ_eff x‖ ∂(S.σ ψ)) - c * S.G_grav ψ := by
    intro ψ hψ hregψ hgψ
    have hae : (fun x => inner ℝ (F x) (outwardNormal S.Φ_eff x)) =ᵐ[(S.σ ψ).restrict (S.surf ψ)]
        fun x => g x * ‖grad3 S.Φ_eff x‖ - c * ‖grad3 S.Φ_eff x‖ := by
      filter_upwards [hregψ] with x hx
      simp only [F, inner_smul_left, RCLike.conj_to_real, inner_grad_outwardNormal hx]
      ring
    have hint_rhs : IntegrableOn (fun x => g x * ‖grad3 S.Φ_eff x‖ - c * ‖grad3 S.Φ_eff x‖)
        (S.surf ψ) (S.σ ψ) :=
      hgψ.sub ((S.integrableOn_grad_Φ ψ hψ).const_mul c)
    refine ⟨hint_rhs.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_sub hgψ ((S.integrableOn_grad_Φ ψ hψ).const_mul c),
      integral_const_mul]
    rfl
  have h0 := hsurf_eval S.Φ₀ ⟨le_rfl, S.hΦ.le⟩ S.ae_regular_endpoints.1 hg_surf0
  have hm := hsurf_eval Φ_m ⟨hΦm_gt.le, hΦm_le⟩ hreg_m hg_surfm
  have hgg := S.gauss_green_band le_rfl hΦm_gt hΦm_le F hF_cd hF_cont hdiv_int h0.1 hm.1
  change ∫ x in S.domBand S.Φ₀ Φ_m, div3 F x = _ at hgg
  have hlhs : ∫ x in S.domBand S.Φ₀ Φ_m, div3 F x =
      (∫ x in S.domBand S.Φ₀ Φ_m, inner ℝ (grad3 g x) (grad3 S.Φ_eff x)) -
        2 * S.Ω ^ 2 * ∫ x in S.domBand S.Φ₀ Φ_m, (g x - c) := by
    rw [setIntegral_congr_fun hopen.measurableSet hdiv_eq,
      integral_sub hGrad_dot_int (hgc_int.const_mul (2 * S.Ω ^ 2)), integral_const_mul]
  have h0_zero : (∫ x in S.surf S.Φ₀, g x * ‖grad3 S.Φ_eff x‖ ∂(S.σ S.Φ₀)) - c * S.G_grav S.Φ₀ = 0 := by
    rw [hc_def, RocheShell.surfAvg]
    field_simp [hG0_pos.ne']
    ring
  have hm_eq : (∫ x in S.surf Φ_m, g x * ‖grad3 S.Φ_eff x‖ ∂(S.σ Φ_m)) - c * S.G_grav Φ_m =
      S.G_grav Φ_m * (S.surfAvg g Φ_m - c) := by
    rw [RocheShell.surfAvg]
    field_simp [_hGm_pos.ne']
  rw [hlhs, h0.2, hm.2, h0_zero, hm_eq] at hgg
  linarith

/-- Helper: `ContDiffOn ℝ 1` for `K ∘ T` and `Ψ ∘ T` on `𝒟_m`. -/
private lemma contDiffOn_integral_comp {φ : ℝ → ℝ} {T : Point3 → ℝ} {T₀ : ℝ} {U : Set Point3}
    (hU : IsOpen U) (hT_cd : ContDiffOn ℝ 1 T U) (hT_pos : ∀ x ∈ U, 0 < T x) (hT₀ : 0 < T₀)
    (hφ_cont : ContinuousOn φ (Set.Ioi 0)) :
    ContDiffOn ℝ 1 (fun x => ∫ θ in T₀..(T x), φ θ) U ∧
    (∀ x ∈ U, grad3 (fun y => ∫ θ in T₀..(T y), φ θ) x = φ (T x) • grad3 T x) := by
  have hF_deriv : ∀ t > 0, HasDerivAt (fun s => ∫ θ in T₀..s, φ θ) (φ t) t := by
    intro t ht
    have hcont_uIcc : ContinuousOn φ (Set.uIcc T₀ t) :=
      hφ_cont.mono (fun s hs => by
        rcases Set.mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact lt_of_lt_of_le hT₀ h1
        · exact lt_of_lt_of_le ht h1)
    have hsm : StronglyMeasurableAtFilter φ (𝓝 t) volume :=
      hφ_cont.stronglyMeasurableAtFilter isOpen_Ioi t ht
    exact intervalIntegral.integral_hasDerivAt_right hcont_uIcc.intervalIntegrable hsm
      (hφ_cont.continuousAt (isOpen_Ioi.mem_nhds ht))
  have hF_cd : ContDiffOn ℝ 1 (fun s => ∫ θ in T₀..s, φ θ) (Set.Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht => (hF_deriv t ht).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (contDiffOn_zero.mpr hφ_cont).congr fun t ht => (hF_deriv t ht).deriv
  refine ⟨hF_cd.comp hT_cd (fun x hx => hT_pos x hx), fun x hx =>
    grad3_comp hU hT_cd hF_deriv hx (hT_pos x hx)⟩

/-- Helper: `ContinuousOn` for `K ∘ T` and `Ψ ∘ T` on `closure 𝒟_m`. -/
private lemma continuousOn_integral_comp {φ : ℝ → ℝ} {T : Point3 → ℝ} {T₀ : ℝ} {Kset : Set Point3}
    (hT_cont : ContinuousOn T Kset) (hT_pos : ∀ x ∈ Kset, 0 < T x) (hT₀ : 0 < T₀)
    (hφ_cont : ContinuousOn φ (Set.Ioi 0)) :
    ContinuousOn (fun x => ∫ θ in T₀..(T x), φ θ) Kset := by
  have hF_cont : ContinuousOn (fun s => ∫ θ in T₀..s, φ θ) (Set.Ioi 0) := by
    intro t ht
    have hcont_uIcc : ContinuousOn φ (Set.uIcc T₀ t) :=
      hφ_cont.mono (fun s hs => by
        rcases Set.mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact lt_of_lt_of_le hT₀ h1
        · exact lt_of_lt_of_le ht h1)
    have hsm : StronglyMeasurableAtFilter φ (𝓝 t) volume :=
      hφ_cont.stronglyMeasurableAtFilter isOpen_Ioi t ht
    exact (intervalIntegral.integral_hasDerivAt_right hcont_uIcc.intervalIntegrable hsm
      (hφ_cont.continuousAt (isOpen_Ioi.mem_nhds ht))).continuousAt.continuousWithinAt
  exact hF_cont.comp hT_cont (fun x hx => hT_pos x hx)

/-- **Theorem 4(1) (Exact 3D potential-averaged downward conduction identity):**
Exact identity for `P_cond^↓` for all `Ω ≥ 0`, reducing at `Ω = 0` to
`(4π G M_p / ΔΦ_m) (K̄(Φ_m) - K̄(Φ₀))`. -/
theorem thm_4_part1_conduction_identity (S : RocheShell) {Φ_m : ℝ} (C : ConductionState S Φ_m)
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
  let g : Point3 → ℝ := fun x => kirchhoffK C.κ C.T₀ (C.T x)
  have hopen := isOpen_domBand S S.Φ₀ Φ_m
  have hK_reg := contDiffOn_integral_comp hopen C.hT_cd
    (fun x hx => C.hT_pos x (subset_closure hx)) C.hT₀_pos C.hκ_cont
  have hK_cont : ContinuousOn g (closure (S.domBand S.Φ₀ Φ_m)) :=
    continuousOn_integral_comp C.hT_cont C.hT_pos C.hT₀_pos C.hκ_cont
  have hgreen := shift_invariant_green_identity S C.hΦm_gt C.hΦm_le hreg_m hG0_pos hGm_pos g
    hK_reg.1 hK_cont C.hGradK_dot_int C.hK_int
    (C.hK_surf_int S.Φ₀ ⟨le_rfl, C.hΦm_gt.le⟩)
    (C.hK_surf_int Φ_m ⟨C.hΦm_gt.le, le_rfl⟩)
  -- Relate `∫_{𝒟_m} ⟨∇g, ∇Φ_eff⟩` to `(Φ_m - Φ₀) * C.P_cond_down` via coarea.
  -- Since `∇g = κ(T) ∇T = -q_cond` on `𝒟_m`, we also need `grad3 g = -q_cond` on `S.surf φ`?
  -- Wait: on `𝒟_m`, `⟨∇g, ∇Φ_eff⟩ = ⟨-q_cond, ∇Φ_eff⟩` everywhere in `𝒟_m`, so integrating
  -- `⟨-q_cond, ∇Φ_eff⟩` over `𝒟_m` equals `∫_{𝒟_m} ⟨∇g, ∇Φ_eff⟩`!
  have hdot_eq : ∀ x ∈ S.domBand S.Φ₀ Φ_m,
      inner ℝ (grad3 g x) (grad3 S.Φ_eff x) = inner ℝ (-C.q_cond x) (grad3 S.Φ_eff x) := by
    intro x hx
    change inner ℝ (grad3 (fun y => ∫ θ in C.T₀..(C.T y), C.κ θ) x) (grad3 S.Φ_eff x) = _
    rw [hK_reg.2 x hx]
    simp [ConductionState.q_cond]
  have hnegq_int : IntegrableOn (fun x => inner ℝ (-C.q_cond x) (grad3 S.Φ_eff x))
      (S.domBand S.Φ₀ Φ_m) volume :=
    C.hGradK_dot_int.congr_fun hdot_eq hopen.measurableSet
  have hco := (lemma_1_coarea_div_grad S le_rfl C.hΦm_gt.le C.hΦm_le
    (fun x => inner ℝ (-C.q_cond x) (grad3 S.Φ_eff x)) hnegq_int).2.2
  have hsurf_neg : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ Φ_m)),
      (∫ x in S.surf φ, inner ℝ (-C.q_cond x) (grad3 S.Φ_eff x) / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)) =
        -C.F_cond φ := by
    have hae_sub : ∀ᵐ φ ∂(volume.restrict (Set.Ioo S.Φ₀ Φ_m)),
        ∀ᵐ x ∂((S.σ φ).restrict (S.surf φ)), grad3 S.Φ_eff x ≠ 0 :=
      ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right C.hΦm_le) S.ae_regular
    filter_upwards [hae_sub] with φ hregφ
    unfold ConductionState.F_cond
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hregφ] with x _
    unfold outwardNormal
    rw [inner_neg_left, inner_smul_right, div_eq_inv_mul]
    ring
  have hint_eq : ∫ φ in S.Φ₀..Φ_m,
      (∫ x in S.surf φ, inner ℝ (-C.q_cond x) (grad3 S.Φ_eff x) / ‖grad3 S.Φ_eff x‖ ∂(S.σ φ)) =
      ∫ φ in S.Φ₀..Φ_m, -C.F_cond φ := by
    rw [intervalIntegral.integral_of_le C.hΦm_gt.le, intervalIntegral.integral_of_le C.hΦm_gt.le]
    have hIoo : volume.restrict (Set.Ioc S.Φ₀ Φ_m) = volume.restrict (Set.Ioo S.Φ₀ Φ_m) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [hIoo]
    exact integral_congr_ae hsurf_neg
  have hvol_eq : ∫ x in S.domBand S.Φ₀ Φ_m, inner ℝ (grad3 g x) (grad3 S.Φ_eff x) =
      ∫ φ in S.Φ₀..Φ_m, -C.F_cond φ := by
    rw [setIntegral_congr_fun hopen.measurableSet hdot_eq, hco, hint_eq]
  have hdPhi_pos : 0 < Φ_m - S.Φ₀ := by linarith [C.hΦm_gt]
  have hid : C.P_cond_down =
      (S.G_grav Φ_m * (S.surfAvg g Φ_m - S.surfAvg g S.Φ₀) +
        2 * S.Ω ^ 2 * ∫ x in S.domBand S.Φ₀ Φ_m, (g x - S.surfAvg g S.Φ₀)) / (Φ_m - S.Φ₀) := by
    unfold ConductionState.P_cond_down
    rw [← hvol_eq, hgreen, div_eq_inv_mul]
  refine ⟨hid, fun hΩ => ?_⟩
  have hG := (lemma_1_gauss_law S ⟨C.hΦm_gt.le, C.hΦm_le⟩ hreg_m).1
  rw [hid, hG, hΩ]
  ring

/-- **Theorem 4(1b) (Necessary 3D hydrostatic heating condition, Eq. (33) / Eq. (53)):**
Given a steady hydrostatic flow (`u ≡ 0`, `q_nonadv = q_cond + S_Poynt`) whose outer boundary
satisfies the independent sign condition `F_cond(Φ_L) + F_Poynt(Φ_L) ≥ 0`, proves
`P_XUV + (Φ_m - Φ₀)⁻¹ ∫_{Φ₀}^{Φ_m} F_Poynt(φ) dφ ≥ P_cond^↓`, and `P_XUV ≥ P_cond^↓`
whenever `F_Poynt(φ) ≤ 0` on `[Φ₀, Φ_m]`. -/
theorem thm_4_part1_hydrostatic_heating (S : RocheShell) {Φ_m : ℝ}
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
  intro F_Poynt
  have hMdot0 : F.Mdot = 0 := by
    unfold SteadyFlow.Mdot SteadyFlow.MdotAt SteadyFlow.u_n
    simp [hHydro]
  have hFtot_eq : ∀ φ ∈ Set.Icc S.Φ₀ S.Φ_L, F.F_tot φ = C.F_cond φ + F_Poynt φ := by
    intro φ hφ
    unfold SteadyFlow.F_tot SteadyFlow.u_n ConductionState.F_cond
    have hpt : ∀ x ∈ S.surf φ,
        F.ρ x * inner ℝ (F.u x) (outwardNormal S.Φ_eff x) * ((1 / 2 : ℝ) * ‖F.u x‖ ^ 2 + F.h x) +
          inner ℝ (F.q_nonadv x) (outwardNormal S.Φ_eff x) =
        inner ℝ (C.q_cond x) (outwardNormal S.Φ_eff x) +
          inner ℝ (S_Poynt x) (outwardNormal S.Φ_eff x) := by
      intro x _
      rw [hHydro x, hFlux x, inner_zero_left, inner_add_left]
      ring
    rw [setIntegral_congr_fun (S.measurableSet_surf φ hφ) hpt,
      integral_add (hFcond_trace φ hφ) (hFpoynt_trace φ hφ)]
  have hFtot_L : F.F_tot S.Φ_L = F.F_nonadv S.Φ_L := by
    unfold SteadyFlow.F_tot SteadyFlow.F_nonadv SteadyFlow.u_n
    simp [hHydro]
  have hcoQ := lemma_1_coarea_div_grad S le_rfl S.hΦ.le le_rfl F.Q_abs
    (by rw [domBand_eq_dom]; exact F.hQ_int)
  have hcoΛ := lemma_1_coarea_div_grad S le_rfl S.hΦ.le le_rfl F.Λ_cool
    (by rw [domBand_eq_dom]; exact F.hΛ_int)
  have hpt_bound : ∀ φ ∈ Set.Icc S.Φ₀ Φ_m, -C.F_cond φ ≤ F.P_XUV + F_Poynt φ := by
    intro φ hφ
    have hφ_full : φ ∈ Set.Icc S.Φ₀ S.Φ_L := ⟨hφ.1, le_trans hφ.2 C.hΦm_le⟩
    have h2L := (lemma_2_energy_flux S F ⟨S.hΦ.le, le_rfl⟩).2
    have h2φ := (lemma_2_energy_flux S F hφ_full).2
    rw [hMdot0, zero_mul, add_zero] at h2L h2φ
    have hQ_sub : ∫ s in S.Φ₀..φ, F.Q_tilde s ≥ 0 := by
      have hco_φ := (lemma_1_coarea_div_grad S le_rfl hφ.1 hφ_full.2 F.Q_abs
        (F.hQ_int.mono_set (domBand_subset_dom S S.Φ₀ φ))).2.2
      have : ∫ s in S.Φ₀..φ, F.Q_tilde s = ∫ x in S.domBand S.Φ₀ φ, F.Q_abs x := hco_φ.symm
      rw [this]
      exact setIntegral_nonneg (isOpen_domBand S S.Φ₀ φ).measurableSet fun x _ => F.hQ_nonneg x
    have hC_sub : ∫ s in φ..S.Φ_L, F.C_tilde s ≥ 0 := by
      have hco_top := (lemma_1_coarea_div_grad S hφ.1 hφ_full.2 le_rfl F.Λ_cool
        (F.hΛ_int.mono_set (domBand_subset_dom S φ S.Φ_L))).2.2
      have : ∫ s in φ..S.Φ_L, F.C_tilde s = ∫ x in S.domBand φ S.Φ_L, F.Λ_cool x := hco_top.symm
      rw [this]
      exact setIntegral_nonneg (isOpen_domBand S φ S.Φ_L).measurableSet fun x _ => F.hΛ_nonneg x
    have hC_split : (∫ s in S.Φ₀..S.Φ_L, F.C_tilde s) - (∫ s in S.Φ₀..φ, F.C_tilde s) =
        ∫ s in φ..S.Φ_L, F.C_tilde s := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hcoΛ.2.1.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hφ.1, hφ_full.2⟩))))
        (hcoΛ.2.1.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hφ.1, hφ_full.2⟩))))
      change (∫ s in S.Φ₀..φ, F.C_tilde s) + (∫ s in φ..S.Φ_L, F.C_tilde s) =
        ∫ s in S.Φ₀..S.Φ_L, F.C_tilde s at hadd
      linarith
    have hQ_tot : ∫ s in S.Φ₀..S.Φ_L, F.Q_tilde s = F.P_XUV := by
      have := hcoQ.2.2
      rw [domBand_eq_dom] at this
      exact this.symm
    rw [hFtot_L] at h2L
    rw [hFtot_eq φ hφ_full] at h2φ
    linarith
  have hdPhi_pos : 0 < Φ_m - S.Φ₀ := by linarith [C.hΦm_gt]
  have hint_le : ∫ φ in S.Φ₀..Φ_m, -C.F_cond φ ≤ ∫ φ in S.Φ₀..Φ_m, (F.P_XUV + F_Poynt φ) :=
    intervalIntegral.integral_mono_on C.hΦm_gt.le hFcond_int.neg
      (intervalIntegrable_const.add hFpoynt_int) hpt_bound
  rw [intervalIntegral.integral_add intervalIntegrable_const hFpoynt_int,
    intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hmain : F.P_XUV + (Φ_m - S.Φ₀)⁻¹ * ∫ φ in S.Φ₀..Φ_m, F_Poynt φ ≥ C.P_cond_down := by
    unfold ConductionState.P_cond_down
    have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hdPhi_pos.le)
    have hsimp : (Φ_m - S.Φ₀)⁻¹ * ((Φ_m - S.Φ₀) * F.P_XUV + ∫ φ in S.Φ₀..Φ_m, F_Poynt φ) =
        F.P_XUV + (Φ_m - S.Φ₀)⁻¹ * ∫ φ in S.Φ₀..Φ_m, F_Poynt φ := by
      field_simp [hdPhi_pos.ne']
    linarith
  refine ⟨hmain, fun hPoynt_le => ?_⟩
  have hint_nonpos : ∫ φ in S.Φ₀..Φ_m, F_Poynt φ ≤ 0 := by
    have := intervalIntegral.integral_mono_on C.hΦm_gt.le hFpoynt_int intervalIntegrable_const hPoynt_le
    simpa using this
  have hterm_nonpos : (Φ_m - S.Φ₀)⁻¹ * ∫ φ in S.Φ₀..Φ_m, F_Poynt φ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hdPhi_pos.le) hint_nonpos
  linarith

/-- **Theorem 4(2) (Potential Dirichlet energy and sharp 3D conductive entropy-production floor):**
1. `I_Φ = G_grav(Φ_m) ΔΦ_m + 2 Ω² ∫_{𝒟_m} (Φ_eff - Φ₀) ≤ G_grav(Φ₀) ΔΦ_m ≤ 4π G M_p ΔΦ_m`
   (and `0 < I_Φ` is proved directly from `hGm_pos` and `Φ₀ < Φ_m`!).
2. `S_cond ≥ (G_grav(Φ_m)(Ψ̄(Φ_m) - Ψ̄(Φ₀)) + 2 Ω² ∫_{𝒟_m} (Ψ(T) - Ψ̄(Φ₀)))² / I_Φ`
   (simplifying at `Ω = 0` to `(4π G M_p / ΔΦ_m) (Ψ̄(Φ_m) - Ψ̄(Φ₀))²`).
3. Equality holds iff `∃ α : ℝ, ∀ᵐ x` in `𝒟_m`, `∇Ψ(T)(x) = α ∇Φ_eff(x)`. -/
theorem thm_4_part2_entropy_floor (S : RocheShell) {Φ_m : ℝ} (C : ConductionState S Φ_m)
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
  intro num
  have hopen := isOpen_domBand S S.Φ₀ Φ_m
  have hsub := domBand_subset_dom S S.Φ₀ Φ_m
  have hdPhi_pos : 0 < Φ_m - S.Φ₀ := by linarith [C.hΦm_gt]
  -- 1. Evaluate `I_Phi` via `shift_invariant_green_identity` with `g = S.Φ_eff`.
  have hPhi_avg : ∀ ψ ∈ Set.Icc S.Φ₀ S.Φ_L, 0 < S.G_grav ψ →
      IntegrableOn (fun x => S.Φ_eff x * ‖grad3 S.Φ_eff x‖) (S.surf ψ) (S.σ ψ) ∧
      S.surfAvg S.Φ_eff ψ = ψ := by
    intro ψ hψ hGψ
    have hpt : ∀ x ∈ S.surf ψ, S.Φ_eff x * ‖grad3 S.Φ_eff x‖ = ψ * ‖grad3 S.Φ_eff x‖ := by
      intro x hx; rw [S.Φ_on_surf ψ hψ x hx]
    have h0 : IntegrableOn (fun x => ψ * ‖grad3 S.Φ_eff x‖) (S.surf ψ) (S.σ ψ) :=
      (S.integrableOn_grad_Φ ψ hψ).const_mul ψ
    have hint : IntegrableOn (fun x => S.Φ_eff x * ‖grad3 S.Φ_eff x‖) (S.surf ψ) (S.σ ψ) :=
      h0.congr_fun (fun x hx => (hpt x hx).symm) (S.measurableSet_surf ψ hψ)
    refine ⟨hint, ?_⟩
    unfold RocheShell.surfAvg RocheShell.G_grav
    rw [setIntegral_congr_fun (S.measurableSet_surf ψ hψ) hpt, integral_const_mul]
    have hGne : ∫ x in S.surf ψ, ‖grad3 S.Φ_eff x‖ ∂(S.σ ψ) ≠ 0 := hGψ.ne'
    field_simp [hGne]
  have hA0 := hPhi_avg S.Φ₀ ⟨le_rfl, S.hΦ.le⟩ hG0_pos
  have hAm := hPhi_avg Φ_m ⟨C.hΦm_gt.le, C.hΦm_le⟩ hGm_pos
  have hGradPhi_dot : IntegrableOn (fun x => inner ℝ (grad3 S.Φ_eff x) (grad3 S.Φ_eff x))
      (S.domBand S.Φ₀ Φ_m) volume := by
    refine C.hGradPhi_sq_int.congr_fun (fun x _ => ?_) hopen.measurableSet
    rw [real_inner_self_eq_norm_sq]
  have hPhi_cd1 : ContDiffOn ℝ 1 S.Φ_eff (S.domBand S.Φ₀ Φ_m) :=
    (S.contDiff_Φ.of_le (by norm_num)).mono hsub
  have hI_green := shift_invariant_green_identity S C.hΦm_gt C.hΦm_le hreg_m hG0_pos hGm_pos
    S.Φ_eff hPhi_cd1 hPhi_cont hGradPhi_dot hPhi_int hA0.1 hAm.1
  rw [hA0.2, hAm.2] at hI_green
  have hI_eq : S.I_Phi Φ_m = S.G_grav Φ_m * (Φ_m - S.Φ₀) +
      2 * S.Ω ^ 2 * ∫ x in S.domBand S.Φ₀ Φ_m, (S.Φ_eff x - S.Φ₀) := by
    unfold RocheShell.I_Phi
    rw [← hI_green]
    refine setIntegral_congr_fun hopen.measurableSet fun x _ => ?_
    exact (real_inner_self_eq_norm_sq _).symm
  have hvol_nonneg : 0 ≤ ∫ x in S.domBand S.Φ₀ Φ_m, (S.Φ_eff x - S.Φ₀) :=
    setIntegral_nonneg hopen.measurableSet fun x hx => by linarith [hx.2.1]
  have hI_pos : 0 < S.I_Phi Φ_m := by
    rw [hI_eq]
    have : 0 ≤ 2 * S.Ω ^ 2 * ∫ x in S.domBand S.Φ₀ Φ_m, (S.Φ_eff x - S.Φ₀) := by positivity
    nlinarith [mul_pos hGm_pos hdPhi_pos]
  have hfin := S.volume_band_ne_top le_rfl C.hΦm_gt.le C.hΦm_le
  have hvol_le : ∫ x in S.domBand S.Φ₀ Φ_m, (S.Φ_eff x - S.Φ₀) ≤
      (S.V_int Φ_m - S.V_int S.Φ₀) * (Φ_m - S.Φ₀) := by
    have hmono : ∫ x in S.domBand S.Φ₀ Φ_m, (S.Φ_eff x - S.Φ₀) ≤
        ∫ _ in S.domBand S.Φ₀ Φ_m, (Φ_m - S.Φ₀) := by
      refine setIntegral_mono_on (hPhi_int.sub (integrableOn_const (hs := hfin)))
        (integrableOn_const (hs := hfin)) hopen.measurableSet fun x hx => ?_
      linarith [hx.2.2]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hmono
    have hV := S.V_int_diff le_rfl C.hΦm_gt.le C.hΦm_le
    change S.V_int Φ_m - S.V_int S.Φ₀ = (volume (S.domBand S.Φ₀ Φ_m)).toReal at hV
    rw [← hV] at hmono
    exact hmono
  have hG0_law := lemma_1_gauss_law S ⟨le_rfl, S.hΦ.le⟩ S.ae_regular_endpoints.1
  have hGm_law := lemma_1_gauss_law S ⟨C.hΦm_gt.le, C.hΦm_le⟩ hreg_m
  have hI_le1 : S.I_Phi Φ_m ≤ S.G_grav S.Φ₀ * (Φ_m - S.Φ₀) := by
    rw [hI_eq]
    have h1 : 2 * S.Ω ^ 2 * ∫ x in S.domBand S.Φ₀ Φ_m, (S.Φ_eff x - S.Φ₀) ≤
        2 * S.Ω ^ 2 * ((S.V_int Φ_m - S.V_int S.Φ₀) * (Φ_m - S.Φ₀)) :=
      mul_le_mul_of_nonneg_left hvol_le (by positivity)
    have hGdiff : S.G_grav Φ_m + 2 * S.Ω ^ 2 * (S.V_int Φ_m - S.V_int S.Φ₀) = S.G_grav S.Φ₀ := by
      linarith [hG0_law.1, hGm_law.1]
    nlinarith
  have hI_le2 : S.G_grav S.Φ₀ * (Φ_m - S.Φ₀) ≤ 4 * Real.pi * S.G * S.M_p * (Φ_m - S.Φ₀) :=
    mul_le_mul_of_nonneg_right (le_trans hG0_law.2.1 hG0_law.2.2) hdPhi_pos.le
  -- 2. Apply `shift_invariant_green_identity` to `g = Ψ ∘ T`.
  let ψ : Point3 → ℝ := fun x => entropyPsi C.κ C.T₀ (C.T x)
  have hφ_cont : ContinuousOn (fun θ => Real.sqrt (C.κ θ) / θ) (Set.Ioi 0) :=
    (C.hκ_cont.sqrt).div continuousOn_id (fun θ hθ => ne_of_gt hθ)
  have hPsi_reg := contDiffOn_integral_comp hopen C.hT_cd
    (fun x hx => C.hT_pos x (subset_closure hx)) C.hT₀_pos hφ_cont
  have hPsi_cont : ContinuousOn ψ (closure (S.domBand S.Φ₀ Φ_m)) :=
    continuousOn_integral_comp C.hT_cont C.hT_pos C.hT₀_pos hφ_cont
  -- Integrability of `⟨∇ψ, ∇Φ_eff⟩` follows from `|⟨u, v⟩| ≤ (‖u‖² + ‖v‖²)/2`!
  have hGradPsi_cont : ContinuousOn (grad3 ψ) (S.domBand S.Φ₀ Φ_m) := by
    have hcont_rhs : ContinuousOn (fun x => (Real.sqrt (C.κ (C.T x)) / C.T x) • grad3 C.T x)
        (S.domBand S.Φ₀ Φ_m) := by
      have hsc : ContinuousOn (fun x => Real.sqrt (C.κ (C.T x)) / C.T x) (S.domBand S.Φ₀ Φ_m) :=
        hφ_cont.comp (C.hT_cont.mono subset_closure) (fun x hx => C.hT_pos x (subset_closure hx))
      exact hsc.smul (C.hGradT_cont.mono subset_closure)
    exact hcont_rhs.congr (fun x hx => hPsi_reg.2 x hx)
  have hdot_meas : AEStronglyMeasurable (fun x => inner ℝ (grad3 ψ x) (grad3 S.Φ_eff x))
      (volume.restrict (S.domBand S.Φ₀ Φ_m)) := by
    have hcont : ContinuousOn (fun x => inner ℝ (grad3 ψ x) (grad3 S.Φ_eff x))
        (S.domBand S.Φ₀ Φ_m) :=
      hGradPsi_cont.inner ((S.continuousOn_grad_Φ.mono (closure_mono hsub)).mono subset_closure)
    exact hcont.aestronglyMeasurable hopen.measurableSet
  have hdot_int : IntegrableOn (fun x => inner ℝ (grad3 ψ x) (grad3 S.Φ_eff x))
      (S.domBand S.Φ₀ Φ_m) volume := by
    have hdom : IntegrableOn (fun x => (1 / 2 : ℝ) * (‖grad3 ψ x‖ ^ 2 + ‖grad3 S.Φ_eff x‖ ^ 2))
        (S.domBand S.Φ₀ Φ_m) volume :=
      (C.hGradPsi_sq_int.add C.hGradPhi_sq_int).const_mul (1 / 2 : ℝ)
    refine Integrable.mono' hdom hdot_meas ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (grad3 ψ x) (grad3 S.Φ_eff x)
    have hamgm : ‖grad3 ψ x‖ * ‖grad3 S.Φ_eff x‖ ≤
        (1 / 2 : ℝ) * (‖grad3 ψ x‖ ^ 2 + ‖grad3 S.Φ_eff x‖ ^ 2) := by
      nlinarith [sq_nonneg (‖grad3 ψ x‖ - ‖grad3 S.Φ_eff x‖)]
    exact le_trans hcs hamgm
  have hPsi_green := shift_invariant_green_identity S C.hΦm_gt C.hΦm_le hreg_m hG0_pos hGm_pos
    ψ hPsi_reg.1 hPsi_cont hdot_int C.hPsi_int
    (C.hPsi_surf_int S.Φ₀ ⟨le_rfl, C.hΦm_gt.le⟩)
    (C.hPsi_surf_int Φ_m ⟨C.hΦm_gt.le, le_rfl⟩)
  -- 3. Quadratic expansion `Q(t) = ∫ ‖∇ψ - t • ∇Φ‖² = S_cond - 2 t num + t² I_Phi ≥ 0`.
  have hquad : ∀ t : ℝ,
      IntegrableOn (fun x => ‖grad3 ψ x - t • grad3 S.Φ_eff x‖ ^ 2) (S.domBand S.Φ₀ Φ_m) volume ∧
      (∫ x in S.domBand S.Φ₀ Φ_m, ‖grad3 ψ x - t • grad3 S.Φ_eff x‖ ^ 2) =
        C.S_cond - 2 * t * num + t ^ 2 * S.I_Phi Φ_m := by
    intro t
    have hpt : ∀ x, ‖grad3 ψ x - t • grad3 S.Φ_eff x‖ ^ 2 =
        ‖grad3 ψ x‖ ^ 2 - 2 * t * inner ℝ (grad3 ψ x) (grad3 S.Φ_eff x) +
          t ^ 2 * ‖grad3 S.Φ_eff x‖ ^ 2 := by
      intro x
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hint1 : IntegrableOn
        (fun x => ‖grad3 ψ x‖ ^ 2 - 2 * t * inner ℝ (grad3 ψ x) (grad3 S.Φ_eff x))
        (S.domBand S.Φ₀ Φ_m) volume :=
      C.hGradPsi_sq_int.sub (hdot_int.const_mul (2 * t))
    have hint2 : IntegrableOn (fun x => t ^ 2 * ‖grad3 S.Φ_eff x‖ ^ 2)
        (S.domBand S.Φ₀ Φ_m) volume :=
      C.hGradPhi_sq_int.const_mul (t ^ 2)
    have hint_all : IntegrableOn (fun x => ‖grad3 ψ x - t • grad3 S.Φ_eff x‖ ^ 2)
        (S.domBand S.Φ₀ Φ_m) volume :=
      (hint1.add hint2).congr_fun (fun x _ => (hpt x).symm) hopen.measurableSet
    refine ⟨hint_all, ?_⟩
    rw [setIntegral_congr_fun hopen.measurableSet (fun x _ => hpt x),
      integral_add hint1 hint2, integral_sub C.hGradPsi_sq_int (hdot_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul, hPsi_green]
    rfl
  set t₀ := num / S.I_Phi Φ_m with ht₀_def
  have hQt₀ := hquad t₀
  have hQt₀_val : C.S_cond - 2 * t₀ * num + t₀ ^ 2 * S.I_Phi Φ_m = C.S_cond - num ^ 2 / S.I_Phi Φ_m := by
    rw [ht₀_def]
    field_simp [hI_pos.ne']
    ring
  have hQt₀_nn : 0 ≤ ∫ x in S.domBand S.Φ₀ Φ_m, ‖grad3 ψ x - t₀ • grad3 S.Φ_eff x‖ ^ 2 :=
    setIntegral_nonneg hopen.measurableSet fun x _ => sq_nonneg _
  have hfloor : C.S_cond ≥ num ^ 2 / S.I_Phi Φ_m := by
    linarith [hQt₀.2, hQt₀_val, hQt₀_nn]
  refine ⟨hI_pos, hI_eq, hI_le1, hI_le2, hfloor, fun hΩ => ?_, ?_⟩
  · have hI0 : S.I_Phi Φ_m = 4 * Real.pi * S.G * S.M_p * (Φ_m - S.Φ₀) := by
      rw [hI_eq, hGm_law.1, hΩ]
      ring
    have hnum0 : num = 4 * Real.pi * S.G * S.M_p *
        (S.surfAvg ψ Φ_m - S.surfAvg ψ S.Φ₀) := by
      simp only [num, ψ, hGm_law.1, hΩ]
      ring
    rw [hI0, hnum0] at hfloor
    have hpi : 4 * Real.pi * S.G * S.M_p ≠ 0 := by have := Real.pi_pos; have := S.hG; have := S.hMp; positivity
    have hsimp : (4 * Real.pi * S.G * S.M_p * (S.surfAvg ψ Φ_m - S.surfAvg ψ S.Φ₀)) ^ 2 /
        (4 * Real.pi * S.G * S.M_p * (Φ_m - S.Φ₀)) =
        (4 * Real.pi * S.G * S.M_p / (Φ_m - S.Φ₀)) * (S.surfAvg ψ Φ_m - S.surfAvg ψ S.Φ₀) ^ 2 := by
      field_simp [hpi, hdPhi_pos.ne']
    linarith
  · constructor
    · intro heq
      have hQ0 : ∫ x in S.domBand S.Φ₀ Φ_m, ‖grad3 ψ x - t₀ • grad3 S.Φ_eff x‖ ^ 2 = 0 := by
        linarith [hQt₀.2, hQt₀_val, heq]
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hQt₀.1).mp hQ0
      refine ⟨t₀, ?_⟩
      filter_upwards [hae0] with x hx
      have hnorm0 : ‖grad3 ψ x - t₀ • grad3 S.Φ_eff x‖ = 0 := sq_eq_zero_iff.mp hx
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    · rintro ⟨α, hα⟩
      have hQα := hquad α
      have hQα_zero : ∫ x in S.domBand S.Φ₀ Φ_m, ‖grad3 ψ x - α • grad3 S.Φ_eff x‖ ^ 2 = 0 := by
        have hae : (fun x => ‖grad3 ψ x - α • grad3 S.Φ_eff x‖ ^ 2) =ᵐ[volume.restrict (S.domBand S.Φ₀ Φ_m)]
            fun _ => (0 : ℝ) := by
          filter_upwards [hα] with x hx
          change ‖grad3 (fun y => entropyPsi C.κ C.T₀ (C.T y)) x - α • grad3 S.Φ_eff x‖ ^ 2 = 0
          rw [hx, sub_self, norm_zero, zero_pow (by norm_num)]
        rw [integral_congr_ae hae, integral_zero]
      have hdiff : C.S_cond - num ^ 2 / S.I_Phi Φ_m = -((α * S.I_Phi Φ_m - num) ^ 2 / S.I_Phi Φ_m) := by
        have h1 : C.S_cond - 2 * α * num + α ^ 2 * S.I_Phi Φ_m = 0 := by linarith [hQα.2, hQα_zero]
        field_simp [hI_pos.ne']
        nlinarith
      have hle : C.S_cond ≤ num ^ 2 / S.I_Phi Φ_m := by
        have hnn : 0 ≤ (α * S.I_Phi Φ_m - num) ^ 2 / S.I_Phi Φ_m := by positivity
        linarith
      linarith

/-- **Theorem 4(3) (Spitzer and power-law conductivity closed forms for `κ₀, p, T₀, T_m > 0`):**
1. Power-law `κ(θ) = κ₀ θ^p` (`κ₀ > 0`, `p > 0`, `0 < T₀`, `0 < T_m`):
   `K(T_m) = (κ₀ / (p + 1)) (T_m^(p+1) - T₀^(p+1))` and
   `Ψ(T_m) = (2 √κ₀ / p) (T_m^(p/2) - T₀^(p/2))`.
2. Spitzer plasma `κ(θ) = κ₀ θ^(5/2)`:
   `K(T_m) = (2/7) κ₀ (T_m^(7/2) - T₀^(7/2))` and
   `Ψ(T_m) = (4/5) √κ₀ (T_m^(5/4) - T₀^(5/4))`. -/
theorem thm_4_part3_spitzer_and_power_law
    {κ₀ p T₀ T_m : ℝ} (hκ₀ : 0 < κ₀) (hp : 0 < p) (hT₀ : 0 < T₀) (hTm : 0 < T_m) :
    kirchhoffK (fun θ => κ₀ * θ ^ p) T₀ T_m =
      (κ₀ / (p + 1)) * (T_m ^ (p + 1) - T₀ ^ (p + 1)) ∧
    entropyPsi (fun θ => κ₀ * θ ^ p) T₀ T_m =
      (2 * Real.sqrt κ₀ / p) * (T_m ^ (p / 2) - T₀ ^ (p / 2)) ∧
    kirchhoffK (fun θ => κ₀ * θ ^ ((5 : ℝ) / 2)) T₀ T_m =
      (2 / 7 : ℝ) * κ₀ * (T_m ^ ((7 : ℝ) / 2) - T₀ ^ ((7 : ℝ) / 2)) ∧
    entropyPsi (fun θ => κ₀ * θ ^ ((5 : ℝ) / 2)) T₀ T_m =
      (4 / 5 : ℝ) * Real.sqrt κ₀ * (T_m ^ ((5 : ℝ) / 4) - T₀ ^ ((5 : ℝ) / 4)) := by
  have hpow : ∀ (q : ℝ), 0 < q →
      kirchhoffK (fun θ => κ₀ * θ ^ q) T₀ T_m =
        (κ₀ / (q + 1)) * (T_m ^ (q + 1) - T₀ ^ (q + 1)) ∧
      entropyPsi (fun θ => κ₀ * θ ^ q) T₀ T_m =
        (2 * Real.sqrt κ₀ / q) * (T_m ^ (q / 2) - T₀ ^ (q / 2)) := by
    intro q hq
    have hpos_uIcc : ∀ θ ∈ Set.uIcc T₀ T_m, 0 < θ := fun θ hθ => by
      rcases Set.mem_uIcc.mp hθ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact lt_of_lt_of_le hT₀ h1
      · exact lt_of_lt_of_le hTm h1
    constructor
    · unfold kirchhoffK
      have hderiv : ∀ θ ∈ Set.uIcc T₀ T_m,
          HasDerivAt (fun s => (κ₀ / (q + 1)) * s ^ (q + 1)) (κ₀ * θ ^ q) θ := by
        intro θ hθ
        have hθp := hpos_uIcc θ hθ
        have hd := (Real.hasDerivAt_rpow_const (p := q + 1) (Or.inl hθp.ne')).const_mul (κ₀ / (q + 1))
        convert hd using 1
        have hqp1 : q + 1 ≠ 0 := by linarith
        simp only [add_sub_cancel_right]
        field_simp [hqp1]
      have hcont : ContinuousOn (fun θ => κ₀ * θ ^ q) (Set.uIcc T₀ T_m) :=
        fun θ hθ => (continuousAt_const.mul
          (Real.continuousAt_rpow_const θ q (Or.inl (hpos_uIcc θ hθ).ne'))).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      ring
    · unfold entropyPsi
      have hderiv : ∀ θ ∈ Set.uIcc T₀ T_m,
          HasDerivAt (fun s => (2 * Real.sqrt κ₀ / q) * s ^ (q / 2))
            (Real.sqrt (κ₀ * θ ^ q) / θ) θ := by
        intro θ hθ
        have hθp := hpos_uIcc θ hθ
        have hd := (Real.hasDerivAt_rpow_const (p := q / 2) (Or.inl hθp.ne')).const_mul
          (2 * Real.sqrt κ₀ / q)
        convert hd using 1
        rw [Real.sqrt_mul hκ₀.le, Real.sqrt_eq_rpow (θ ^ q), ← Real.rpow_mul hθp.le,
          div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hθp]
        have hexp : q * (1 / 2 : ℝ) + (-1 : ℝ) = q / 2 - 1 := by ring
        rw [hexp]
        field_simp [hq.ne']
      have hcont : ContinuousOn (fun θ => Real.sqrt (κ₀ * θ ^ q) / θ) (Set.uIcc T₀ T_m) := by
        intro θ hθ
        have hθp := hpos_uIcc θ hθ
        exact (((continuousAt_const.mul
          (Real.continuousAt_rpow_const θ q (Or.inl hθp.ne'))).sqrt).div
          continuousAt_id hθp.ne').continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      ring
  have hp_res := hpow p hp
  have hsp_res := hpow ((5 : ℝ) / 2) (by norm_num)
  refine ⟨hp_res.1, hp_res.2, ?_, ?_⟩
  · rw [hsp_res.1]
    have h1 : (5 : ℝ) / 2 + 1 = (7 : ℝ) / 2 := by norm_num
    rw [h1]
    ring
  · rw [hsp_res.2]
    have h2 : (5 : ℝ) / 2 / 2 = (5 : ℝ) / 4 := by norm_num
    rw [h2]
    ring

end AtmosphericEscape.Proofs

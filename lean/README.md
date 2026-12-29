<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

This partial formalization proves selected bounds and reductions from Theorems 1–5. It takes steps of this paper's own proof as explicit hypotheses, including shell identities, averaged estimates and the exobase flux split. The steady shell results require the finite-volume assumptions below. See [Scope and unformalized parts](#scope-and-unformalized-parts) for the missing cases.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | every proof step checked by Lean's kernel | passed |
| nanoda | an independent proof checker | passed |
| Comparator | all 31 declarations match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_atmospheric_escape_bounds/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Radiative Cooling Caps Atmospheric Outflow from Planets of Any Shape, Spin and Tide

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_atmospheric_escape_bounds).

## What is proved

All 31 declarations listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) (exported from `AtmosphericEscape/Paper/Statements.lean`) are proved in Lean `v4.37.1` using only Lean's three standard axioms (zero custom Lean axioms):

- **11 declarations marked `PROVED`** (proved directly from Mathlib with no `RocheShell`, flow, or conduction structures, including the direct scalar implication from Eq. (2.16) below):
  - Theorem 1(2) and Appendix A.1 (`thm_1_cardano_envelope`): direct scalar cubic consequence `y + 2 Γ y³ ≤ 1` of Eq. (2.16) (`1 - y ≥ transcRHS Γ y` for `0 ≤ Γ` and `0 ≤ y ≤ 1`, whose shell premise is separately proved for finite-volume steady shells in `thm_1_transcendental`), and for `Γ > 0` Cardano root uniqueness and uniform ratio `1 ≤ y_cub / y_* ≤ 1.0714` for any transcendental root `y_* ∈ (0, 1)` satisfying its defining equation `1 - y_* = transcRHS Γ y_*` (without the `Γ → 0⁺` / `Γ → ∞` asymptotic matching claims).
  - Theorem 1(5) and Appendix A.1 (`thm_1_ballistic_sharpness`): bounds `0 < ballisticY Γ ≤ (4 Γ)^(-1/3)` for `Γ > 0`, `Γ → 0⁺` limit `1`, and `Γ → ∞` limit `2^(-1/3)` normalized by `(2 Γ)^(-1/3)` rather than `y_*`.
  - Theorem 3(3) and Appendix A.2 (`thm_3_dipole_closed_form`): closed-form evaluation of the dipole integral `S_dip(ξ)` for `ξ ≥ 1`, `S_dip(1) = 1`, `S_dip(ξ) < ξ` for `ξ > 1`, and `O(ξ^(-2))` large-`ξ` expansion (integral and properties of `S_dip` only).
  - Theorem 4(3) (`thm_4_closed_forms`): exact Spitzer (`p = 5/2`) and general power-law (`p > 0`) closed forms for `K(T)` and `Ψ(T)` for `κ₀ > 0` and positive temperatures `T₀, T_m > 0`.
  - Theorem 5(a)(1)–(2) (`thm_5a_roche_shadow_jensen`, `thm_5a_optical_depth_closure`): 3D Roche-shadow Jensen inequality (for positive beam parameters `F_XUV, σ_abs, m_abs > 0`, a measurable positive finite-area shadow `D_Roche`, and nonnegative integrable `n_abs` supported over `D_Roche`) and the single-cutoff self-consistent XUV optical-depth cooling closure using the shadow–disk intersection area `A_star = vol(D_Roche ∩ {‖b‖ ≤ R_star})` rather than `π R_*²` and omitting minimization over cutoff radii (for `F_XUV, σ_abs, m_abs, Λ₀ > 0`, `R_star, E0plus ≥ 0`, measurable finite-volume `Dom_Roche` and `D_Roche` with projection containment `impactParam '' Dom_Roche ⊆ D_Roche`, nonnegative `n_abs` supported on `Dom_Roche` with `m_abs * n_abs ≤ ρ`, `ρ ≥ 0`, global absorber integrability `hn_int`, outer-halo `ρ²` integrability `hρ_sq_int`, and the paper's explicit cooling-budget hypothesis).
  - Theorem 5(b) (undivided in the paper; split here into four declarations — three marked `PROVED` here plus `thm_5b_energy_bridge` below): sharp two-branch kinetic exobase envelope for finite velocity measures with finite second moment (`thm_5b_kinetic_exobase_envelope`), exact Radon-measure attainment for all `λ_J > 0` (`thm_5b_radon_attainment`), and smooth compactly supported `C_c^∞(ℝ³)` `ε`-approximants with exact moments (`thm_5b_smooth_supremum`; the upper bound is proved for finite measures in `thm_5b_kinetic_exobase_envelope`, while the passage from smooth densities to measures and the resulting supremum equality are not separately checked).
  - Two analytic / 1D radial realizations: the centrifugal term in the derivation of Eq. (2.2), `Δ(-½ ‖Ω × r‖²) = -2 ‖Ω‖²` (`centrifugal_laplacian`), and 1D spherical cold ballistic Euler radial mass-flux and momentum identities and finite-shell `[R₀, R_L]` cooling integral (`cold_ballistic_euler_realization`, for `G, M_p, R₀, Mdot, Λ₀, u_inf > 0` and `R₀ < R_L`; omits the 3D PDE, the energy equation involving `Q_abs` in Eq. (A.5), and the improper `[R₀, ∞)` integral in Eq. (A.6)).
- **20 conditional declarations** (`PROVED GIVEN` explicit typed hypotheses, with zero custom Lean axioms):
  - **16 finite-volume 3D shell declarations** taking `RocheShell` (and, where applicable, `SteadyFlow`, `IonFlow`, `OpenFieldPartition`, or `ConductionState`):
    - Lemma 1(2) (`lemma_1_gauss_law`, formula and uniform upper bounds), Lemma 1(3) (`lemma_1_coarea_div_grad`, integrable `L¹` branch derived from Federer's weighted coarea formula), and Lemma 2 (`lemma_2_energy_flux`, separate-integrable-budget case and mass constancy).
    - Theorem 1(1) (`thm_1_transcendental`), Theorem 1(3) (`thm_1_strong_cooling`), Theorem 1 zero-cooling branch (`thm_1_energy_limit_zero_cooling`, with the normalized bound `y ≤ 1` for `E_in > 0`), and Theorem 1(4) / Corollary 1 (`cor_1_rotating_bound`).
    - Theorem 2(a) steady recirculation (`thm_2a_recirculation`), Theorem 2(b)(1) standalone photon limit (`thm_2b_photon_limit`, requiring only `α_B ≥ 0` on `IonFlow`), and Theorem 2(b)(2) partial-ionization recombination (`thm_2b_partial_ionization`).
    - Theorem 3(1) open-field cubic ceiling (`thm_3_open_field_cubic`), Theorem 3(2) open-field recombination (`thm_3_open_field_recomb`, with an integrable weighted second-moment ceiling on the open zone), and Theorem 3 single-closed-level zero-outflow branch (`thm_3_closed_zero_outflow`).
    - Theorem 4(1) conduction identity (`thm_4_conduction_identity`), hydrostatic heating (`thm_4_hydrostatic_heating`), and Theorem 4(2) conductive entropy-production floor with `a.e.` proportional-gradient equality characterization (`thm_4_entropy_floor`).
  - **2 abstract averaged integration declarations** (no `RocheShell`, assuming intermediate steps of the paper's proof):
    - `thm_2a_averaged_quadratic_law` (assumes `Φ₀ < Φ_L`, `G, M_p, Λ₀ > 0`, nonnegative mean mass flux `0 ≤ meanMdot`, the averaged energy budget `hBudget`, interval-integrable mean cooling `hC_int` and inverse weight `hInvInt`, positive denominator `0 < G_grav φ * uRmsSq φ` a.e. `hDenPos`, and shellwise Cauchy–Schwarz cooling floor `hCS`).
    - `thm_2a_fatou_time_average` (assumes `Φ₀ ≤ Φ_L`, nonnegative measurable interval-integrable cooling functions `C_seq n`, nonnegative interval-integrable `L`, finite-time cooling budgets `hBudget`, convergence of the finite-time budget bounds `hB_lim`, and the a.e. pointwise `liminf` cooling floor `hLiminf`).
  - **1 abstract pre-split exobase bridge declaration** (no `RocheShell`; fourth declaration for Theorem 5(b)):
    - `thm_5b_energy_bridge` (local kinetic-energy bound plus an abstract constant-`Φ_exo` sum bridge for integrable pre-split fluxes `j_in, j_bound, q_in, q_bound` unconnected to `μ_exo`, assuming first- and third-moment integrability `hMom1_int` / `hMom3_int`, both inward-zero conditions `j_in = 0` and `q_in = 0` on `S_exo`, and both integrated bound-population conditions `∫ j_bound = 0` and `∫ q_bound ≥ 0`; omits the non-equipotential surface bound and the `ℝ³` velocity-space split of `μ_exo`).
  - **1 conditional variational profile identity** (no `RocheShell`):
    - `variational_ode_attainment` (Theorem 1(5): inverse-profile integral and derivative identities for `Mdot, E_in, ΔΦ, b > 0` conditional on the scalar equality `heq` selecting the profile; `b` is not tied to `Λ₀` and no attaining 3D flow is constructed).

## What is assumed (explicit structure fields and hypotheses, zero custom axioms)

### Assumed shell-interface identities and record hypotheses

`RocheShell` is an abstract finite-volume 3D equipotential-shell interface. Distinct from the background textbook theorems (Federer's weighted coarea formula, the 3D Gauss–Green divergence theorem, and Gauss's law) absent from Mathlib `v4.37.1`, `RocheShell` assumes the **applied integral identities and potential relations directly for the supplied abstract objects** `(Φ_eff, M_p, surf, σ, V_int)` without proving that `surf` and `σ` are geometric level surfaces with 2D Hausdorff surface measure or that `Φ_eff` is the gravitational–tidal–centrifugal potential of mass `M_p`:

1. **Assumed weighted-coarea (`coarea_weighted`, for `Φ₀ ≤ φ₁ ≤ φ₂ ≤ Φ_L`) and subshell Gauss–Green (`gauss_green_band`, for `Φ₀ ≤ φ₁ < φ₂ ≤ Φ_L`) applications** on subshells `domBand φ₁ φ₂` (critical levels included) for the supplied `surf` and `σ`. (The divided-gradient coarea formula for `L¹` functions, Lemma 1(3), is proved from `coarea_weighted` and `ae_grad_ne_zero` in `AtmosphericEscape/Proofs/Core.lean`.)
2. **Assumed base Gauss-law application (`gauss_law_base`)** on `surf Φ₀` and **applied full Poisson equation (`laplacian_Φ`: `ΔΦ_eff = -2 Ω²` on `dom`)** for the supplied `Φ_eff`, `G`, `M_p`, `Ω`, and `V_int Φ₀`.
3. **A.e. nonvanishing level gradient (`ae_regular`):** assumes only that `∇Φ_eff ≠ 0` `σ_φ`-a.e. on a.e. level `φ ∈ (Φ₀, Φ_L)` — this is weaker than and does not assert the smooth-manifold conclusion of Lemma 1(1) (Morse–Sard / Regular Value Theorem).
4. **Domain, finite shell volume, and geometric regularity fields:** open domain `isOpen_dom`, `Φ₀ < Φ_eff < Φ_L` on `dom`, interior `C²` potential `contDiff_Φ`, `continuousOn_grad_Φ` on `closure dom`, measurable level surfaces with `Φ_eff = φ` on `surf φ` and containment (`surf_sub_closure`, `surf_interior_sub`), nonnegative `V_int`, finite band volume `volume_band_ne_top` (on all bands up to `Φ_L`), `V_int_diff`, and `integrableOn_grad_Φ` on every level in `[Φ₀, Φ_L]`.
5. **Flow and conduction records (described separately):**
   - `SteadyFlow`: positive measurable `ρ`, nonnegative `h, Q_abs, Λ_cool`, separate `L¹` heating/cooling on `dom`, `C¹` interior mass and total-energy fluxes continuous up to `closure dom` with integrable surface traces (including non-advective and kinetic terms), and steady pointwise mass and energy conservation.
   - `IonFlow`: nonnegative measurable `n_ion`, nonnegative `n_neut, Γ_ion`, `L¹` ionization and recombination terms on `dom`, `C¹` interior ion flux continuous up to `closure dom` with integrable surface traces, and steady pointwise ion continuity.
   - `ConductionState` (on a nested subshell `𝒟_m = {Φ₀ < Φ_eff < Φ_m}`, `Φ₀ < Φ_m ≤ Φ_L`; contains no steady conservation law): positive `T` on `closure 𝒟_m` (`C¹` on `𝒟_m`, `T` and `∇T` continuous on `closure 𝒟_m`), positive `T₀`, positive continuous `κ` on `(0, ∞)`, and volume/surface integrability of `K(T)`, `Ψ(T)`, `∇K(T)·∇Φ_eff`, `‖∇Ψ(T)‖²`, `‖∇Φ_eff‖²`, and weighted surface traces on `[Φ₀, Φ_m]`.

### Own steps of the paper assumed as hypotheses

The following steps argued in the paper are taken as explicit hypotheses (fields or theorem arguments across the 20 conditional declarations above, plus the direct scalar premise of `thm_1_cardano_envelope` separately proved in `thm_1_transcendental`) rather than derived in Lean:

1. **Applied shell identities (`RocheShell.gauss_law_base`, `gauss_green_band`, `coarea_weighted`):** applying the background integral theorems to the supplied abstract `RocheShell` objects `(Φ_eff, M_p, surf, σ)` rather than deriving the geometric/mass identifications.
2. **Full potential Poisson equation (`RocheShell.laplacian_Φ`):** assumes the full Eq. (2.2) `ΔΦ_eff = -2 Ω²` on `dom` (derived in Section 2.1 of the paper; `centrifugal_laplacian` proves only the centrifugal term, while `AtmosphericEscape/Proofs/Core.lean` uses the full assumed equation).
3. **Enclosed-volume difference (`RocheShell.V_int_diff`) and weaker applied a.e.-level regularity (`RocheShell.ae_regular`):** supplies the subshell volume difference used in Theorem 4 and the weaker applied regularity conclusion of Lemma 1(1) without proving the smooth-manifold assertion.
4. **Critical-set nullity (`RocheShell.ae_grad_ne_zero`):** zero 3D Lebesgue measure of `{∇Φ_eff = 0}` on `𝒟` (argued in Section 2.1 of the paper from real-analyticity of the potential).
5. **Prescribed level regularity (`RocheShell.ae_regular_endpoints`, `hreg_m`) and positive base gravitational flux (`hG0_pos`):** nonzero gradient a.e. on the prescribed boundary levels `Σ_{Φ₀}`, `Σ_{Φ_L}`, and `Σ_{Φ_m}` (Theorems 4(1)–(2)), which does not follow from an a.e.-level property alone, and `0 < G_grav(Φ₀)` in `thm_4_conduction_identity` and `thm_4_entropy_floor` (which follows in the paper from positive outer gravity and the flux monotonicity comparison).
6. **Averaged Theorem 2(a) intermediate steps (`thm_2a_averaged_quadratic_law`, `thm_2a_fatou_time_average`):** the averaged energy budget and shellwise Cauchy–Schwarz cooling floor (`hBudget`, `hCS`), and the finite-time cooling budgets, convergence of the finite-time budget bounds (`hB_lim`), pointwise a.e. `liminf` cooling floor (`hLiminf`), and limiting integrability (`hL_int`), are assumed rather than derived from stochastic ensembles or unsteady flows.
7. **Theorem 5(b) exobase bridge inputs (`thm_5b_energy_bridge`):** takes separate first-moment integrability (`hMom1_int` and pointwise `‖v‖` integrability on `S_exo`, argued by Cauchy–Schwarz in Eq. (2.62) and derived in `thm_5b_kinetic_exobase_envelope` but imported directly in the bridge) and integrable pre-split fluxes `j_in, j_bound, q_in, q_bound` unconnected to `μ_exo`, assuming both inward-zero conditions (`j_in = 0`, `q_in = 0` on `S_exo`) and both integrated bound-population conditions (`∫ j_bound = 0`, `∫ q_bound ≥ 0`) rather than deriving them from a velocity-space split of `μ_exo`.
8. **Variational profile selection equality (`variational_ode_attainment`):** assumes `Mdot, E_in, ΔΦ, b > 0` and the scalar equality `heq` selecting the inverse profile without tying `b` to `Λ₀` or constructing an attaining 3D flow.

## Scope and unformalized parts

- **Shell and flow scope:** `RocheShell` covers finite-volume shells with represented endpoint surfaces (`volume_band_ne_top`), so the paper's unbounded limiting shell extending to infinity (`Φ_L = 0` via subshell limits `Φ_L' ↑ Φ_L`) is outside this formalization. `SteadyFlow` and `IonFlow` assume steady pointwise conservation and classical `C¹` interior fluxes continuous up to `closure dom`; the paper's weak-flux (`W^{1,1}` / divergence-measure) alternative and streamtube bundles with lateral energy loss are not formalized.
- **Unformalized parts of numbered results:**
  - **Lemma 1:** Lemma 1(1) (Morse–Sard smooth-manifold regularity) is not formalized (`ae_regular` assumes only `∇Φ_eff ≠ 0` `σ_φ`-a.e. on a.e. level, not the manifold assertion). Lemma 1(2) (`lemma_1_gauss_law`) proves the exact flux formula and uniform upper bounds (positivity and pairwise monotonicity of `G_grav` are not separately asserted). Lemma 1(3) (`lemma_1_coarea_div_grad`) formalizes the `L¹` integrable-function branch, not the arbitrary nonnegative measurable branch allowing infinite integrals.
  - **Lemma 2:** `lemma_2_energy_flux` formalizes the separate-integrable-budget case (`Q_abs, Λ_cool ∈ L¹`) and mass constancy; the net-source-only case (`Q_abs - Λ_cool ∈ L¹`), absolute continuity, and differential form are not formalized.
  - **Theorem 1:** Streamtube-bundle versions are not formalized. Theorem 1(2) (`thm_1_cardano_envelope`) omits asymptotic matching as `Γ → 0⁺, ∞`. Theorem 1(3) omits strictness for rotating planets. Theorem 1(5) (`thm_1_ballistic_sharpness`, `variational_ode_attainment`) omits asymptotic normalization against `y_*`, derivation that the Euler flow satisfies the implicit equation, `Γ = 0` attainment, endpoint scaling laws, and construction of a 3D attaining flow (`variational_ode_attainment` proves conditional inverse-profile integral and derivative identities given `Mdot, E_in, ΔΦ, b > 0` and `heq`, with `b` not tied to `Λ₀`; `cold_ballistic_euler_realization` omits the 3D PDE, the energy equation in Eq. (A.5), and the improper `[R₀, ∞)` integral in Eq. (A.6)).
  - **Theorem 2:** The full stationary-ensemble and deterministic long-time-average physical regimes of 2(a)(ii)–(iii) and 2(b), the equality/slack criteria of 2(a), and the mass-flux bound of 2(b)(1) are not formalized beyond the two abstract integration steps.
  - **Theorem 3:** Streamtube-bundle versions, averaged 3(2), the infinite-shielding (`S_eff = ∞`) zero-outflow cases (only single-closed-level `thm_3_closed_zero_outflow` is proved), the sharpness remark in 3(1), and in 3(3) the field-line derivation of the open fraction, `S_eff = S_dip`, and ceiling ratios are not formalized.
  - **Theorem 4:** Theorem 4(2) proves the `a.e.` proportional-gradient condition `∃ α, ∇Ψ(T) = α ∇Φ_eff` on `𝒟_m` without concluding global affineness `Ψ(T) = α Φ_eff + β` on a connected open shell.
  - **Theorem 5:** Theorem 5(a) assumes global absorber integrability (`hn_int : Integrable n_abs volume`), and Theorem 5(a)(2) (`thm_5a_optical_depth_closure`) proves the single-cutoff bound using the shadow–disk intersection area `A_star = vol(D_Roche ∩ {‖b‖ ≤ R_star})` rather than `π R_*²` and omits minimization over cutoff radii. Theorem 5(b) (undivided in the paper; split here into four declarations) omits the passage from smooth `C_c^∞(ℝ³)` densities to finite measures and the resulting supremum equality (`thm_5b_smooth_supremum` proves `ε`-approximants with exact moments), and `thm_5b_energy_bridge` omits the general non-equipotential surface bound `∫ m (Φ_L - Φ_eff(r)) j_esc dS`, the `ℝ³` velocity-space decomposition of `Mdot` and `E_dot_exo` for `μ_exo`, and the derivation of `q_in = 0` from vanishing inward superthreshold number flux.
  - **Section 3 and Appendix B:** Numerical evaluations, plots, tables, and astrophysical estimates are outside the formalization.

## Comparison scope

`RegistryChallenge.lean` and `comparator.json` compare all 31 declarations listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) (every exported declaration in `AtmosphericEscape/Paper/Statements.lean`), and `PrintAxioms.lean` and `scripts/check.sh` audit all 31 declarations.

For the full file guide and checker details, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean 4 via `elan` (matching `lean-toolchain`: `leanprover/lean4:v4.37.1`) and run from the `lean/` directory:

```bash
bash scripts/check.sh
```

Expected final lines:

```text
PASS Source scan and claim-map format.
Audited 31 distinct declarations across 31 mapped rows (0 unmapped).
PASS All mapped declarations use only permitted kernel axioms.
PASS Build, source scan and mapped declaration audit.
```

To print the type and kernel axiom dependencies of all 31 statements directly:

```bash
lake env lean PrintAxioms.lean
```

To verify that `RegistrySolution` matches the open statements in `RegistryChallenge` via `lake comparator`:

```bash
lake --no-cache comparator --config=comparator.json
```

Copyright (C) Dave Goel 2026–now. All rights reserved.

# Radiative Cooling Caps Atmospheric Outflow from Planets of Any Shape, Spin and Tide

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/HFJCG.WCVTH  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25735523  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25655144

## Abstract

How fast can a planet lose its atmosphere to space? Estimates usually combine an energy budget with a fitted heating efficiency and with approximate factors for tides and rotation. We prove five theorems in three dimensions that need no fitted efficiency. They are conditional on stated physical inputs, such as a lower bound Λ₀ ρ² on the radiative cooling of gas of density ρ. The main tool is Gauss's law. Through each level surface of the combined gravitational, tidal and centrifugal potential, the total gravity of a planet of given mass is the same for every shape and every tide, and rotation only lowers it. (1) If a steady flow rises everywhere in a shell between two such surfaces, and no net heat or work flows inward, then the mass-loss rate has an explicit ceiling. For weak cooling it is the energy limit. For strong cooling it grows only like the 2/3 power of the input power, and at a fixed tidal factor the mass of the planet cancels. (2) For turbulent flows that also fall back, but receive no mean energy from above, a ceiling holds at a given rms speed. (3) A magnetic field that closes part of each surface lowers both strong-cooling ceilings, for a dipole by factors in closed form. (4) Without rotation, and if the conductivity depends only on temperature, the average heat conducted down through a shell depends only on the temperatures on its two boundary surfaces, whatever the gas does in between. The entropy produced by conduction has a sharp lower bound. (5) The absorbed stellar power has a ceiling without an assumed absorption radius, and the flux of particles that escape from the exobase has a sharp ceiling in terms of density and kinetic temperature. Computed steady winds in one, two and three dimensions obey the bounds that apply to them. With a reference cooling rate for hydrogen, we estimate for which of 5,531 known exoplanets cooling limited the escape in their youth.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_atmospheric_escape_bounds/tree/main/lean

**Partial formalization.** Lean 4 and nanoda checked the proofs. `lake comparator` matched all 31 proved declarations to their Lean statements. Eleven are direct. Twenty are conditional, including steps of this paper's own proof taken as hypotheses. Theorems 1–5 each have selected bounds and reductions in Lean. None is formalized in full. No custom Lean axioms are used. See [the proof guide](lean/README.md) for the assumptions and omissions.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_atmospheric_escape_bounds/

## Contents

- `paper/radiative_cooling_caps_atmospheric_outflow_v2.pdf`: the paper (v2, 37 pages).
- `paper/radiative_cooling_caps_atmospheric_outflow_v2.tex`: its LaTeX source.
- `paper/fig1_universal_escape_law.pdf, paper/fig4_exoplanet_demographics.pdf, paper/fig2_benchmarks_and_magnetosphere.pdf, paper/fig3_conduction_and_exobase.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_atmospheric_escape_bounds/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_atmospheric_escape_bounds/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 11:50:44 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981689** (`2026-12-26 13:32:07 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_atmospheric_escape_bounds/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_atmospheric_escape_bounds/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 02:20:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982091** (`2026-12-29 02:40:39 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_atmospheric_escape_bounds/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_atmospheric_escape_bounds/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (29 files: lean/) | RFC 3161 (DigiCert): `2026-12-29 01:18:18 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 01:18 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

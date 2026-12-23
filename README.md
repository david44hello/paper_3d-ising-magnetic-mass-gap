# Any Magnetic Field Opens a 3D Ising Mass Gap and Pins Down Critical Exponents

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/UUQMY.WFWUT  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25553545  
**Zenodo Concept DOI:** [10.5281/zenodo.25316113](https://doi.org/10.5281/zenodo.25316113)  
**Hexagon:** [hexagon:2612.03270](https://hexagonmath.org/2612.03270)

This repository contains the frozen manuscript ([`paper/3d_ising_magnetic_mass_gap_v3.pdf`](paper/3d_ising_magnetic_mass_gap_v3.pdf), `v3`), public LaTeX source with figures ([`paper/3d_ising_magnetic_mass_gap.tex`](paper/3d_ising_magnetic_mass_gap.tex) and `paper/figures/`), and Lean 4 formalization companion (`lean/` and `comparator/`) for *Any Magnetic Field Opens a 3D Ising Mass Gap and Pins Down Critical Exponents*.

## Summary

Magnetic perturbations of the critical Ising model have been understood in dimensions `d = 2` and `d ≥ 4`, yet dimension three remained open. Here we construct the scaling limit `Φ_t` of the critical nearest-neighbour Ising model on `ℤ³` in a uniform magnetic field `h = t / s_R`. Whenever `t ≠ 0`, we prove that `Φ_t` is Euclidean invariant, reflection positive, and not Gaussian, and that its Osterwalder–Schrader Hamiltonian has a simple vacuum and a finite positive mass gap `m(t) > 0`. We also prove that `R m_lat(t / s_R) → m(t)` as `R → ∞`, and that `ξ₂(h) / ξ_exp(h)` tends to a finite limit strictly inside `(0, 1)`. By combining a shell bound with a GHS susceptibility estimate we establish uniform relative mixing at the magnetic scale `R`. Using the zero-field spin dimension `Δ ∈ (1/2, 3/4)`, we prove that `ν_h = 1 / (3 - Δ)` and `δ = (3 - Δ) / Δ`, establish pointwise `n`-point limits and susceptibility sum rules, and find how the Lee–Yang measure `μ` scales near `0`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/3d_ising_magnetic_mass_gap_v3.pdf` | Frozen `v3` manuscript PDF (21 pages) |
| `paper/3d_ising_magnetic_mass_gap.tex` | Public LaTeX source for `v3` (with `paper/figures/`) |
| `lean/` | Lean 4 (`v4.35.0`, with Mathlib) formalization (`IsingMag`) of all numbered theorems, propositions, and corollaries, from six printed results of Huang, `0` custom axioms |
| `comparator/` | Sandboxed `lake comparator` challenge file and configuration (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_3d-ising-magnetic-mass-gap/tree/v3/lean (checked with `lake comparator` using `nanoda` 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000053&version=1 ). All 7 checked statements (Theorems 1.1, 1.2, and 1.3, Propositions 6.1 and 8.1, and Corollaries 7.1 and 8.2, with no step of this paper assumed) are proved from six printed results of Huang (Hexagon 2612.02399v1), namely Theorem 1.1 there, the upper bound of Theorem 14.4, (4.20), (7.12), Corollary 14.7 with (14.19), and (15.9), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms).

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

```bash
cd lean
bash scripts/check.sh
```

For the comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 05:49:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981282** (`2026-12-23 07:00:14 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

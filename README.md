# Any Magnetic Field Opens a 3D Ising Mass Gap and Pins Down Critical Exponents

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v201` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25316113](https://doi.org/10.5281/zenodo.25316113)  
**Hexagon:** [hexagon:2612.03270](https://hexagonmath.org/2612.03270)

This repository contains the frozen manuscript (`v201`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Any Magnetic Field Opens a 3D Ising Mass Gap and Pins Down Critical Exponents*.

## Summary

We construct the scaling limit of the nearest-neighbour Ising model on the cubic lattice at critical temperature in a magnetic field. Every nonzero scaled field gives a Euclidean invariant, reflection-positive, non-Gaussian field with a positive finite mass gap; the rescaled inverse exponential correlation length converges to that gap, and the ratio of the second-moment length to the exponential length has a limit strictly between zero and one. We prove a relative mixing estimate for arbitrary spin events at the magnetic scale, identify the magnetic correlation-length exponent `1 / (3 - Δ)` and critical isotherm exponent `(3 - Δ) / Δ`, obtain pointwise scaling limits for connected spin correlations identified with thermodynamic derivatives, and determine the scaling of the Lee–Yang zero measure near the origin.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/3d_ising_magnetic_mass_gap_v201.pdf` | Frozen `v201` manuscript PDF (16 pages) |
| `paper/3d_ising_magnetic_mass_gap.tex` | Public LaTeX source for `v201` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`IsingMag`, `7` unconditional `PROVED` + `19` conditional `PROVED GIVEN` = `26` mapped declarations, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file and configuration (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`lean/` & `comparator/` — `7` unconditional `PROVED` + `19` conditional `PROVED GIVEN`, `0` custom axioms):** Lean's mathematical library does not yet contain Ising Gibbs states or the Osterwalder–Schrader reconstruction, so the constructions of Theorems 1.1 and 1.2 are not formalized; selected deductions of the paper are, and they are checked with `lake comparator` using `nanoda 0.4.32`. The magnetic exponents, the gap law of Theorem 1.1, the correlation-length exponent of Theorem 1.2, the equation of state of Theorem 1.3 with the convergence of all derivatives, the finite Lee–Yang theorem, the beta integral of Section 7, the decay and recursion steps of Sections 3–6, and the moment inequality behind Corollary 8.2 are proved in Lean 4, with the inputs that the paper takes from zero-field scale estimates or derives from its constructions (among them the bounded holomorphic extensions of Section 7) as explicit hypotheses.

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

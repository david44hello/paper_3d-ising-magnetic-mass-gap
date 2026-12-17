# Lean proofs: deductive steps of the massive three-dimensional Ising field theory and its magnetic critical exponents

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d-ising-magnetic-mass-gap).

This folder proves in Lean 4, with Lean's mathematical library, selected deductions of the paper: the magnetic exponents `1/(3 − Δ)` and `(3 − Δ)/Δ` and their ranges; the transfer of regular variation from the magnetic scale to the magnetization, the critical isotherm, the pressure and all their derivatives (Theorem 1.3); the correlation-length exponent (Theorem 1.2); the gap law of Theorem 1.1; the log-convexity, cross-ratio, covariance and recursion steps of Sections 3–6; the finite Lee–Yang theorem; the beta integral for the candidate Lee–Yang limit density; and the strict moment inequality behind Corollary 8.2, given the identification of the two lengths with moments of the time marginal. Inputs that the paper takes from its references or from its probabilistic constructions enter as explicit hypotheses. Every theorem uses only Lean's three standard axioms. The constructions of Theorems 1.1 and 1.2 themselves are not formalized: Lean's library does not yet contain Ising Gibbs states or the Osterwalder–Schrader reconstruction.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 26 distinct declarations across 26 mapped rows (9 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).

<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-23-000053](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000053&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 23, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d-ising-magnetic-mass-gap/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: the critical 3D Ising model in a magnetic field

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d-ising-magnetic-mass-gap).

This folder proves the main results of the paper in Lean 4 for the nearest-neighbour Ising model on ℤ³ itself:

- Theorem 1.1, the magnetic field, its symmetries and its mass gap,
- Theorem 1.2, mixing and the correlation length,
- Theorem 1.3, the equation of state and the Lee–Yang zeros,
- Proposition 6.1, the convergence of the lattice mass with the sharp bound (6.1),
- Corollaries 7.1 and 8.2, the amplitude ratios, and the strict inequality for the ratio of the two correlation lengths,
- Proposition 8.1, the limits of the point correlations with the sum rule (8.1).

**What is assumed.** The hypotheses are six printed results of T. C. Huang, *Construction of the three-dimensional Ising conformal field theory* ([Hexagon 2612.02399v1](https://hexagonmath.org/2612.02399v1)) on the model at its critical coupling. No step of the paper itself is a hypothesis. The proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

[WHAT_TO_READ.md](WHAT_TO_READ.md) lists them and says where the statements and definitions are, and where the Lean proof takes another route than the text.

## How to verify

Install [elan](https://github.com/leanprover/elan), which selects the Lean version of `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected last line:

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).

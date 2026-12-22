# Lean 4 formalization: the critical 3D Ising model in a magnetic field

The paper's link is on the [front page of this repository](../README.md).

- **Comparison.** `RegistryChallenge.lean` states the seven main theorems with all their definitions, using only Mathlib. The proofs of the seven are left open for the comparison. `RegistrySolution.lean` gives access to the proofs in the library, and `comparator.json` names the theorems.
- **Library.** `IsingMag/` proves them. The hypotheses are six printed results of T. C. Huang ([Hexagon 2612.02399v1](https://hexagonmath.org/2612.02399v1)) on the model at its critical coupling. No step of the paper itself is a hypothesis. The proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

[WHAT_TO_READ.md](WHAT_TO_READ.md) lists the inputs and says where the statements and definitions are, and where the Lean proof takes another route than the text.

## How to verify

Install [elan](https://github.com/leanprover/elan), which selects the Lean version of `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected last line:

```text
PASS Build, source scan and mapped declaration audit.
```

To compare the seven theorems with their statements:

```bash
lake comparator --config=comparator.json
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).

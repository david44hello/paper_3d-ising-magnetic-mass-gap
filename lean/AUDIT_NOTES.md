# Audit notes

- `CLAIM_MAP.tsv` lists every numbered result of the paper: the three theorems, Lemmas 3.1 and 3.2, Propositions 6.1 and 8.1, and Corollaries 7.1 and 8.2. All of them have a Lean declaration. The column `scope_class` names the hypotheses. All of them are printed results of T. C. Huang, except `AvgBounds` in the two lemmas, which the library derives from these results.
- `AUDIT.md` is Lean's own report on the axioms of these declarations. `scripts/check.sh` makes the report again and compares.
- `../comparator/Challenge.lean` repeats the definitions of `IsingMag/Definitions.lean` and adds the seven main statements without proofs.
- The files `Defs`, `Paper/Statements.lean` and a part of `Proofs` of version 2, with statements about abstract interfaces, are replaced by the present files, which speak about the Ising model itself.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).

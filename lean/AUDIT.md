# Kernel axiom audit

Lean reported dependencies for 12 distinct declarations in 12 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `IsingMag.amplitude_ratios` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.dingSongSunComparison` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.equation_of_state` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.exists_contraction` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.exists_oscillation` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.length_ratio_lt_one` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.magnetic_field` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.magnetic_length` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.mass_convergence` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.mass_gap_unique` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.point_limits` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.tendsto_boxMean_stateMagnetization` | 13 | `Classical.choice`, `Quot.sound`, `propext` |

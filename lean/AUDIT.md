# Kernel axiom audit

Lean reported dependencies for 26 distinct declarations in 26 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 9.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `IsingMag.cor_7_1_amplitude` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.cor_8_2_nonconstant` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.cor_8_2_strict_length` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.eq_2_1_b_ratio` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.eq_2_2_consequences` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.eq_4_1_lattice_mass` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.lemma_3_2_exponents` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.lemma_3_2_first_cost` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.sec1_exponents` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.sec3_3_cross_ratio` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.sec4_logconvex_lower` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.sec5_4_contractivity` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.sec5_4_cov_domination` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.sec6_1_logconvex_decay` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.sec6_2_recursion` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.sec6_3_choice_of_r` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.sec7_2_asano_contraction` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.sec7_2_edge_factor` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.sec7_2_finite_lee_yang` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.sec7_3_beta_integral` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.sec7_3_derivatives` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.thm_1_1_gap_law` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.thm_1_2_length_exponent` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.thm_1_3_all_derivatives` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.thm_1_3_magnetization` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingMag.thm_1_3_pressure` | 9 | `Classical.choice`, `Quot.sound`, `propext` |

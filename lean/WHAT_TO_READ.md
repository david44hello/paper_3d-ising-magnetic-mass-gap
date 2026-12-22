# What to read in this Lean 4 formalization

The main results of *Any Magnetic Field Opens a 3D Ising Mass Gap and Pins Down Critical Exponents* are proved here for the nearest-neighbour Ising model on ℤ³ itself: finite Gibbs weights on ±1 spins, their infinite-volume limits and the laws of the rescaled spin field. The hypotheses are six printed results of T. C. Huang, listed below. No step of the paper itself is a hypothesis. Every proof uses only the three standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## The main results

| Paper | Lean | File |
|---|---|---|
| Theorem 1.1 | `IsingMag.magnetic_field` | `IsingMag/Paper/MagneticField.lean` |
| Theorem 1.2 | `IsingMag.magnetic_length` | `IsingMag/Paper/MagneticLength.lean` |
| Theorem 1.3 | `IsingMag.equation_of_state` | `IsingMag/Paper/EquationOfState.lean` |
| Proposition 6.1 with (6.1) | `IsingMag.mass_convergence` | `IsingMag/Paper/MassConvergence.lean` |
| Corollary 7.1 | `IsingMag.amplitude_ratios` | `IsingMag/Paper/AmplitudeRatios.lean` |
| Corollary 8.2 | `IsingMag.length_ratio_lt_one` | `IsingMag/Paper/LengthRatio.lean` |
| Proposition 8.1 with (8.1) | `IsingMag.point_limits` | `IsingMag/Paper/PointLimits.lean` |

To check what is claimed, read these seven statements and `IsingMag/Definitions.lean`, which contains every definition they use. Its only import is Mathlib. `../comparator/Challenge.lean` has the same definitions and the seven statements in one file.

Two short theorems in `IsingMag/Lattice/Consistency.lean`, given all six inputs, tie the statements together. `mass_gap_unique` says that the field at `t ≠ 0` has only one mass gap, so `m₁ = m(1)` is the same number in Theorems 1.1 and 1.2, Proposition 6.1 and Corollary 7.1. `tendsto_boxMean_stateMagnetization` says that the magnetization of Theorem 1.3, a limit over boxes, is the mean of a spin in the infinite-volume state of Corollary 7.1, so the amplitude `M` is the same. Proposition 8.1 fixes its amplitude by its first clause, `b_R m(t/s_R) → M t^p` for all `t > 0`, with the mean in the infinite-volume state, so it is the same number too.

## The six inputs

All of them are printed in T. C. Huang, *Construction of the three-dimensional Ising conformal field theory*, [Hexagon 2612.02399v1](https://hexagonmath.org/2612.02399v1).

| Lean | Place there | Content |
|---|---|---|
| `ZeroFieldMoments` | Theorem 1.1, a part | At zero field all joint moments of the rescaled spin on Schwartz functions converge, `1/2 < Δ < 3/4`, and the two-point function of the limit is a constant times abs(x − y)^(−2Δ). |
| `ZeroFieldLimit` | Theorem 1.1 | The same, and the limit is Euclidean invariant, and its fourth cumulant is strictly negative on nonzero nonnegative tests with compact support. |
| `PlusBoundaryBound` | Theorem 14.4 | The mean of a central spin with plus boundary at distance `r ≥ 1` is at most a constant times the square root of `A_r`. |
| `PairAverageBound` | (4.20) | The pair function at maximum distance `r ≥ 1` is comparable to the average `A_r`. |
| `AverageRatioBound` | (7.12) | Power bounds for the ratios `A_r / A_L`. |
| `ConditionalOdds` | Corollary 14.7 with (14.19) | Bounds for the joint law of two separated sets of spins in finite free subgraphs with arbitrary fields. |
| `OscillationBound` | (15.9) | An oscillation bound for fields of finite support that vanish on a cube. |

These are seven Lean predicates for six printed results, because Theorem 1.1 there has a short form for Theorem 1.3 here. Theorem 1.3 uses only `ZeroFieldMoments` and `PlusBoundaryBound`. The other six theorems use `ZeroFieldLimit`, which contains `ZeroFieldMoments`, and the last five rows.

The library proves the correlation inequalities that the paper cites: Griffiths, Fortuin–Kasteleyn–Ginibre (from Mathlib), Griffiths–Hurst–Sherman (`Lattice/GHS.lean`), Theorem 1.1 of Ding, Song and Sun for finite fields (`Lattice/DingSongSun.lean`), and the finite Lee–Yang theorem (`Proofs/LeeYang.lean`). It also proves the reconstruction of the Hilbert space and its semigroup from reflection positivity (`Lattice/HilbertEvolution.lean`, `Lattice/FieldHilbert.lean`).

`Lattice/InputsExample.lean` gives explicit numbers that satisfy `ZeroFieldMoments` and `PlusBoundaryBound` together. They are not the correlations of a spin model.

## How the objects are defined

- **Critical coupling.** `criticalCoupling` is the infimum of the couplings `β ≥ 0` at which the mean of the central spin with plus boundary stays away from zero as the box grows.
- **States.** `criticalState h` is the limit of the Gibbs laws of free cubes. Theorem 1.1 shows that the limit exists and does not depend on the boundary condition.
- **The scale.** `criticalScale R` is `s_R` of (1.1), and `cubeAverage`, `realAverage` are the averages `A_r`.
- **The field.** `magneticLaw R t` is the law of `X_R` on real tempered distributions with the topology of pointwise convergence and its Borel sets. `magneticLimit t` is the limit law `Φ_t`.
- **The gap.** `HasMassGap μ m` says that there is a Hilbert space with the scalar product of reflection positivity and a semigroup that translates in the first coordinate, such that the only invariant vectors are the multiples of the vacuum, and on the orthogonal complement of the vacuum the norm at time `u` is exactly `exp (−m u)`. So `m` is the infimum of the spectrum of the generator there.
- **Lengths.** `latticeMass h` is the inverse correlation length along an axis, `decayRate h` the supremum of the rates of uniform exponential bounds in the Euclidean norm, `secondMomentLength h` the second moment length.
- **Point correlations.** `latticePoint R x` is the site `⌊R x⌋`, and `pointCumulant R t x` is `U_{R,n}(x)` of Section 8. `jointCumulant` is the sum over all partitions of the index set, so a site that occurs twice is counted twice.

Limits are written with Lean's `limUnder`, which has an arbitrary value if a limit does not exist. The limits for the zero-field correlations `stateCorr` are proved to exist in `tendsto_boxCorr`. Those for `criticalState` and `magneticLimit` exist by the first two clauses of Theorem 1.1, and those for `latticeMass`, at all small fields `h ≠ 0`, by Theorem 1.2. A sum that does not converge has the value 0 in Lean. In Corollaries 7.1 and 8.2 the limit of the ratio of the lengths is positive, so for all small `h > 0` neither sum in `secondMomentLength h` has the value 0 for this reason. The second moment of the covariance measure is stated to be finite.

In Mathlib the image of a law under a map that is not measurable is an arbitrary value. The maps used here are continuous (`blockField_continuous` and `continuous_pullField` in `Lattice/FieldMaps.lean`), so `magneticLaw R t` is the law of `X_R` for `R ≥ 1`.

## Differences from the text of the paper

The statements are those of the paper. Lean says a little more in two places: the limit at `t = 0` is not Gaussian either, and in (1.2) the two events have a positive joint probability. Several proofs take another route.

- **Theorem 1.1.** The laws are shown to be tight with one compact set of distributions, given by an integral kernel (`Lattice/OctantKernel.lean`, `Lattice/Tightness.lean`). They are identified by their characteristic functions, and the field is cut off far away (`Lattice/CharLimit.lean`).
- **The gap.** It is proved for `t = 1` and carried to the other `t ≠ 0` by dilation and spin reversal (`Lattice/GapTransport.lean`).
- **Theorem 1.3.** The derivatives converge by bounded holomorphic extensions (`Proofs/Extension.lean`), and the measure of the zeros is found from its Stieltjes transform (`Proofs/Inversion.lean`).
- **Corollary 7.1.** The mass of the covariance measure comes from two bounds for the increase of the magnetization (`Lattice/Susceptibility.lean`).
- **Corollary 8.2.** The paper uses the continuous density from Proposition 8.1. The Lean proof uses the covariance measure only. Its tails in time decay at the rate of the gap (`Lattice/TimeMarginal.lean`). Equality of the two lengths would force the exponential law, for which a ball of radius `r` has mass at most of order `r²`. The lower bound in (1.3) and `AverageRatioBound` give more mass (`Lattice/SmallBalls.lean`, `Lattice/StrictMoment.lean`).
- **Proposition 8.1.** The bound of a moment by a sum over pairings, (2.13) of Huang's paper, is not cited but proved, with finite sets of edges (`Lattice/EdgeSets.lean`, `Lattice/PairingBound.lean`). Instead of holomorphic interpolations and the identity theorem the Lean proof uses that reflected moments are convex in the number of steps (`Lattice/ShiftBound.lean`). With the uniform moment bound, a shift of a group by `m` steps across a gap of order `R` costs at most a constant times `m / R` (`Lattice/PointShift.lean`). The derivatives in the field are taken for real fields (`Lattice/FieldDerivative.lean`).

## Where the steps of the proof are

| Paper | Lean file | What stands there |
|---|---|---|
| Section 2 | `Lattice/Averages.lean`, `Lattice/Scale.lean`, `Lattice/LocalLimit.lean` | the averages `A_r`, the scale `s_R`, uniqueness of the state |
| (2.3), (3.2), Lemma 3.1 | `Lattice/Response.lean`, `Lattice/Interpolate.lean` | the magnetization at the magnetic scale, the oscillation bound in a constant field |
| Lemma 3.2 | `Lattice/Contraction.lean`, `Lattice/MagneticContraction.lean` | contraction across a shell |
| (1.2) | `Lattice/Mixing.lean`, `Lattice/MixingBound.lean`, `Lattice/UniformMixing.lean` | uniform mixing |
| (1.3), (4.1) | `Lattice/PairLower.lean`, `Lattice/PairBounds.lean` | bounds for the pair covariance, the lattice mass |
| Section 5 | `Lattice/LawLimit.lean`, `Lattice/LimitLaw.lean`, `Lattice/ReflectionPositive.lean`, `Lattice/MassGap.lean` | the limit law, its symmetries, reflection positivity, the gap |
| Section 6 | `Lattice/MassUpper.lean`, `Lattice/BlockCovariance.lean`, `Lattice/PinnedRecursion.lean`, `Lattice/TwoShells.lean`, `Lattice/SharpBound.lean`, `Lattice/MassLimit.lean` | both bounds for the lattice mass, (6.1) |
| Section 7 | `Lattice/Amplitude.lean`, `Lattice/Pressure.lean`, `Lattice/PartitionZeros.lean`, `Lattice/EquationOfState.lean`, `Lattice/CovarianceMeasure.lean` | the amplitude, the pressure, the zeros, the covariance measure |
| Section 8, Appendix A | `Lattice/MomentBound.lean`, `Lattice/PointShift.lean`, `Lattice/PointConvergence.lean`, `Lattice/PointDensity.lean`, `Lattice/CumulantDecay.lean`, `Lattice/PointWeighted.lean`, `Lattice/LatticeSumRule.lean`, `Lattice/PointAssembly.lean` | the uniform moment bound, limits at single points, the density, exponential decay, the sum rule |

## How to check

`./scripts/check.sh` builds the library from the sources, scans them, and prints the axioms of the mapped declarations.

Written with the help of AI.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).

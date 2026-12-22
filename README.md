# The critical 3D Ising model in a magnetic field: mass gap, correlation length and equation of state

This repository contains Lean 4 proofs of the main results of *Any Magnetic Field Opens a 3D Ising Mass Gap and Pins Down Critical Exponents*. The model is the nearest-neighbour Ising model on ℤ³ at its critical coupling, in a constant magnetic field `h`. The field is tied to a length `R` by `h = t/s_R`, where `s_R²` is the variance of a smoothed block spin of size `R` at zero field.

Seven theorems are compared with independent statements. `Δ`, between 1/2 and 3/4, is the spin dimension of the zero-field limit, `y = 3 - Δ` and `p = Δ/y`.

1. **Theorem 1.1** (`magnetic_field`). For each real `t` the rescaled spin field converges in law, with all moments, to one random distribution `Φ_t`. It is Euclidean invariant, reflection positive and not Gaussian. For `t ≠ 0` its time evolution has a simple vacuum and the mass gap `m(t) = |t|^(1/y) m(1)` with `m(1) > 0`.
2. **Theorem 1.2** (`magnetic_length`). For `|t|` in a compact interval of `(0, ∞)`: events on two sets of spins, one of them in a cube of radius at most `R`, are nearly independent at distances of at least a constant times `R`, with an exponential bound in the distance over `R`. The covariance of two spins has two-sided bounds, and the correlation length along an axis has order `R`. It has the exponent `-1/y` as `h → 0`, and at fixed `t ≠ 0` its inverse times `R` converges to `m(t)`.
3. **Theorem 1.3** (`equation_of_state`). For `t > 0` the magnetization and the increase `P(h) - P(0)` of the pressure have the scaling limits `M t^p` and `M t^(1+p)/(1+p)`, with all derivatives. The zeros of the finite partition functions lie on the unit circle in the variable `exp(-2h)`, and the scaling of their limiting measure near `h = 0` is computed.
4. **Proposition 6.1** (`mass_convergence`). The sharp exponential bound for the covariance at Euclidean distances of at least `R`: for every rate below `m(t)` there is one constant for all large `R`.
5. **Corollary 7.1** (`amplitude_ratios`). Two amplitude ratios converge as `h ↓ 0`.
6. **Corollary 8.2** (`length_ratio_lt_one`). The second moment length divided by the exponential correlation length tends to a limit strictly between 0 and 1 as `h ↓ 0`.
7. **Proposition 8.1** (`point_limits`). For `t > 0` and `n ≥ 2` the rescaled joint cumulants of the spins at the `n` sites `⌊R x_i⌋` converge, locally uniformly at distinct points, to a function that is continuous there and is the density of the connected `n`-point function of `Φ_t`. With the first point at the origin they converge in `L¹` with an exponential weight, and the integral of the limit over the other points is the derivative of order `n - 1` of `M t^p`.

**The theorems are conditional.** Their hypotheses are six printed results of T. C. Huang, *Construction of the three-dimensional Ising conformal field theory* ([Hexagon 2612.02399v1](https://hexagonmath.org/2612.02399v1)): the scaling limit at zero field, and estimates for the critical model and for finite Ising models. Theorem 1.3 uses two of them. They are written out as hypotheses, and no axioms are added. No step of the paper itself is assumed. All proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

[Paper](https://doi.org/10.5281/zenodo.25316113) · [Statements](lean/RegistryChallenge.lean) · [Proofs](lean/RegistrySolution.lean) · [Metadata](lean/formalization.yaml) · [How to verify](lean/README.md)

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

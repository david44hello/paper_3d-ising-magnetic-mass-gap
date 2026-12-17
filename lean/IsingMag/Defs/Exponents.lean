-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The magnetic exponents and the magnetic scale

Notation of Section 1 of the paper. `Δ` is the spin dimension of the zero-field critical limit.

* `yh Δ = 3 - Δ` (the magnetic scaling dimension `y_h`),
* `pExp Δ = Δ / y_h` (the exponent `p`; the magnetization varies regularly with exponent `p`),
* `deltaExp Δ = 1 / p` (the critical isotherm exponent `δ`),
* `alphaExp Δ = (1 + p) / 2` (the Lee–Yang exponent `α` of Theorem 1.3),
* `bScale s R = R ^ 3 / s R` (the scale `b_R = R³ / s_R` of equation (1.1), for a given
  normalization `s : ℝ → ℝ`, `R ↦ s_R`).
-/

@[expose] public section

namespace IsingMag

/-- `y_h = 3 - Δ`. -/
noncomputable def yh (Δ : ℝ) : ℝ := 3 - Δ

/-- `p = Δ / y_h`. -/
noncomputable def pExp (Δ : ℝ) : ℝ := Δ / yh Δ

/-- `δ = 1 / p`. -/
noncomputable def deltaExp (Δ : ℝ) : ℝ := 1 / pExp Δ

/-- `α = (1 + p) / 2`. -/
noncomputable def alphaExp (Δ : ℝ) : ℝ := (1 + pExp Δ) / 2

/-- `b_R = R³ / s_R`. -/
noncomputable def bScale (s : ℝ → ℝ) (R : ℝ) : ℝ := R ^ 3 / s R

end IsingMag

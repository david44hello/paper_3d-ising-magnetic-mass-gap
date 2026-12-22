-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Decay
public import IsingMag.Lattice.EuclidShell
public import IsingMag.Lattice.Steps

/-!
# The intermediate results of Section 6

* `BlockDecay t m lam`: (6.2), the covariance of two block spins of radius `lam R` at Euclidean
  distance at least `r R` is at most a constant times `exp (-m r)`, for each fixed `r` and all large
  `R`.
* `PinnedDecay t m lam`: (6.3), the same for the range of the normalized indicator of a constant
  assignment of one block over the assignments of the other.
* `RateBelow t ν`: exponential decay of the pair covariance at the rate `ν / R` in the Euclidean norm,
  with a constant that may depend on `R`.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingMag

/-- The field `t / s_R` as a constant field. -/
noncomputable abbrev magField (t R : ℝ) : Site → ℝ := constField (t / criticalScale R)

/-- The radius of the blocks. -/
noncomputable abbrev blockRadius (lam R : ℝ) : ℕ := ⌊lam * R⌋₊

/-- (6.2). -/
def BlockDecay (t m lam : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ᶠ R : ℝ in atTop, ∀ z : Site, r * R ≤ siteNorm z →
    covar criticalCoupling (magField t R)
        (blockSpin (closedCube 0 (blockRadius lam R)) (avg criticalCoupling (blockRadius lam R)))
        (blockSpin (closedCube z (blockRadius lam R)) (avg criticalCoupling (blockRadius lam R)))
      ≤ C * Real.exp (-(m * r))

/-- (6.3). -/
def PinnedDecay (t m lam : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ᶠ R : ℝ in atTop, ∀ z : Site, r * R ≤ siteNorm z →
    ∀ e : Bool, stateRange criticalCoupling (magField t R) (closedCube z (blockRadius lam R))
        (signedAgree (closedCube 0 (blockRadius lam R)) e)
      ≤ C * Real.exp (-(m * r)) * stateExpect criticalCoupling (magField t R)
          (agreeOn (closedCube 0 (blockRadius lam R) : Finset Site) fun _ => e)

/-- Exponential decay of the pair covariance at the rate `ν / R` for all large `R`. -/
def RateBelow (t ν : ℝ) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∃ C : ℝ, ∀ x : Site,
    |stateCov (t / criticalScale R) x| ≤ C * Real.exp (-(ν * siteNorm x / R))

end IsingMag

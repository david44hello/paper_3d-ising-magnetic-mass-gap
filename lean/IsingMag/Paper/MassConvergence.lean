-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Paper.MagneticLength
public import IsingMag.Lattice.SharpBound

/-!
# Proposition 6.1 for the critical Ising model on `ℤ³`

Convergence of the lattice mass in magnetic units, with the sharp exponential bound (6.1).  The
hypotheses are printed results of T. C. Huang, Hexagon 2612.02399v1, on the model at its
critical coupling.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

/-- **Proposition 6.1.**  Given the printed results in the hypotheses, let `t ≠ 0`, `h = t / s_R`,
and let `m(t) = |t| ^ (1 / y_h) m₁` be the gap of the continuum field `Φ_t`.

* `R` times the inverse correlation length along an axis converges to `m(t)`;
* (6.1): for every `0 < ν < m(t)` there is a constant `C` with
  `K_h(x) ≤ C A_R exp (-ν |x| / R)` for all `x` of Euclidean norm at least `R`, for all large `R`;
* `R` times the supremum of the rates of exponential decay that hold in every direction converges to
  the same limit. -/
theorem mass_convergence (Δ : ℝ)
    (hlimit : ZeroFieldLimit criticalCorr Δ)
    (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hpair : PairAverageBound criticalCorr) (hratio : AverageRatioBound criticalCorr)
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hosc : OscillationBound criticalCoupling (cubeAverage criticalCorr)) :
    ∃ m₁ : ℝ, 0 < m₁ ∧ ∀ t : ℝ, t ≠ 0 →
      HasMassGap (magneticLimit t) (|t| ^ (1 / yh Δ) * m₁) ∧
      Tendsto (fun R : ℝ => R * latticeMass (t / criticalScale R)) atTop
        (𝓝 (|t| ^ (1 / yh Δ) * m₁)) ∧
      (∀ ν : ℝ, 0 < ν → ν < |t| ^ (1 / yh Δ) * m₁ → ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ x : Site,
        R ≤ ‖scaled 1 x‖ → stateCov (t / criticalScale R) x
          ≤ C * realAverage criticalCorr R * Real.exp (-(ν * ‖scaled 1 x‖ / R))) ∧
      Tendsto (fun R : ℝ => R * decayRate (t / criticalScale R)) atTop
        (𝓝 (|t| ^ (1 / yh Δ) * m₁)) := by
  have hin : CriticalInputs Δ := ⟨hlimit, hplus, hpair, hratio, hodds, hosc⟩
  obtain ⟨-, -, m₁, hm₁, h⟩ := magnetic_length Δ hlimit hplus hpair hratio hodds hosc
  refine ⟨m₁, hm₁, fun t ht => ?_⟩
  obtain ⟨hgap, hmass, hrate⟩ := h t ht
  exact ⟨hgap, hmass, fun ν hν0 hν => sharp_bound hin ht hgap hν0 hν, hrate⟩

end IsingMag

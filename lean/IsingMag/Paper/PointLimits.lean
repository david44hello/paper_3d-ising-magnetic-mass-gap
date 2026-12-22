-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Definitions
import IsingMag.Lattice.CellIntegral
import IsingMag.Lattice.CumulantDecay
import IsingMag.Lattice.CumulantSummable
import IsingMag.Lattice.PointAssembly
import IsingMag.Lattice.PointDensity
import IsingMag.Lattice.PointShift
import IsingMag.Lattice.PointWeighted

/-!
# Proposition 8.1 for the critical Ising model on `ℤ³`

Limits of the connected correlations at single points, and the sum rules.  The hypotheses are
printed results of T. C. Huang, Hexagon 2612.02399v1, on the model at its critical coupling.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-- **Proposition 8.1 (Point correlations and sum rules).**  Given the printed results in the
hypotheses, let `t > 0`, and let `n = k + 1 ≥ 2` be
the number of points.  There is a function `U` of `n` points of `ℝ³` such that

* `U` is continuous on tuples of distinct points, and `U_{R,n} → U` locally uniformly there;
* `U` is the density of the connected `n`-point function of `Φ_t`: for all Schwartz tests `f i` the
  product `∏ f_i(x_i) U(x)` is integrable, and its integral is the joint cumulant of the `Φ_t(f_i)`,
  so nothing is supported on coincidences;
* for some `c > 0` that may depend on `n` and `t`, with the first point at the origin, `U` is
  integrable in the other points with the weight `exp (c max |x_i|)`, and `U_{R,n} → U` in `L¹` with
  this weight;
* the integral of `U(0, x_2, …, x_n)` is the derivative of order `n - 1` of `M t ^ p` at `t`.

Here `M > 0` is the amplitude of Theorem 1.3: `b_R m(t / s_R) → M t ^ p` for all `t > 0`.  The
states and the law of `Φ_t` exist by Theorem 1.1, `magnetic_field`, under the same hypotheses. -/
theorem point_limits (Δ : ℝ)
    (hlimit : ZeroFieldLimit criticalCorr Δ)
    (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hpair : PairAverageBound criticalCorr) (hratio : AverageRatioBound criticalCorr)
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hosc : OscillationBound criticalCoupling (cubeAverage criticalCorr)) :
    ∃ M : ℝ, 0 < M ∧
      (∀ t : ℝ, 0 < t →
        Tendsto (fun R => bScale criticalScale R * stateMagnetization (t / criticalScale R)) atTop
          (𝓝 (M * t ^ pExp Δ))) ∧
      ∀ t : ℝ, 0 < t → ∀ k : ℕ, 1 ≤ k → ∃ U : (Fin (k + 1) → Space) → ℝ,
        -- limits at distinct points
        ContinuousOn U {x | Function.Injective x} ∧
        TendstoLocallyUniformlyOn (fun (R : ℝ) (x : Fin (k + 1) → Space) => pointCumulant R t x) U
          atTop {x | Function.Injective x} ∧
        -- the density of the connected function
        (∀ f : Fin (k + 1) → 𝓢(Space, ℝ),
          Integrable (fun x : Fin (k + 1) → Space => (∏ i, f i (x i)) * U x) ∧
          ∫ x : Fin (k + 1) → Space, (∏ i, f i (x i)) * U x
            = jointCumulant (magneticLimit t : Measure TemperedField)
                fun (i : Fin (k + 1)) (ω : TemperedField) => ω (f i)) ∧
        -- convergence in `L¹` with an exponential weight, the first point at the origin
        (∃ c : ℝ, 0 < c ∧
          Integrable (fun y : Fin k → Space =>
            U (Fin.cons (0 : Space) y : Fin (k + 1) → Space) * Real.exp (c * ‖y‖)) ∧
          Tendsto (fun R : ℝ => ∫⁻ y : Fin k → Space, ENNReal.ofReal
            (|pointCumulant R t (Fin.cons (0 : Space) y : Fin (k + 1) → Space)
                - U (Fin.cons (0 : Space) y : Fin (k + 1) → Space)| * Real.exp (c * ‖y‖)))
            atTop (𝓝 0)) ∧
        -- the sum rule
        ∫ y : Fin k → Space, U (Fin.cons (0 : Space) y : Fin (k + 1) → Space)
          = iteratedDeriv k (fun s : ℝ => M * s ^ pExp Δ) t := by
  have hin : CriticalInputs Δ := ⟨hlimit, hplus, hpair, hratio, hodds, hosc⟩
  exact point_limits_of hin (point_density hin (point_convergence hin))
    (weighted_limit (cumulant_decay hin)) (cumulant_sum hin (cumulant_summable hin)) cell_integral

end IsingMag

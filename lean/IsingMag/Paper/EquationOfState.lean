-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Definitions
import IsingMag.Lattice.EquationOfState

/-!
# Theorem 1.3 for the critical Ising model on `ℤ³`

The statement speaks about real spins on finite cubes and their limits.  Its hypotheses are two
printed results of T. C. Huang, Hexagon 2612.02399v1, at the critical coupling: parts of Theorem 1.1
and the upper bound of Theorem 14.4.  Everything else is proved, including the comparison inequality
of Ding, Song and Sun that the argument uses.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

/-- **Theorem 1.3 (Equation of state).**  Given the two printed results in the hypotheses, let
`P(h)` be the infinite-volume log partition function per site and `m(h)` the mean of a spin in
infinite volume, for the nearest-neighbour Ising model on `ℤ³` at the critical coupling with
constant field `h`.  Let `Δ` be the spin dimension of the zero-field limit, `p = Δ / (3 - Δ)`,
`α = (1 + p) / 2`, `b_R = R³ / s_R`.  Then there is `M > 0` with

* `b_R m(t / s_R) → M t ^ p` and `R³ (P(t / s_R) - P(0)) → M t ^ (1 + p) / (1 + p)`, locally
  uniformly for `t > 0` with all derivatives,
* `m` varies regularly at `0+` with exponent `p = 1 / δ`,
* the zeros `w = exp (-2 i θ)` of the box partition functions lie on the unit circle, their
  averages in the variable `sin² θ` converge weakly to a probability measure `μ` on `[0, 1]`, and
  `R³ μ([0, u / s_R²]) → M sin(π α) / (π α) u ^ α` for every `u > 0`.

The limits `P` and `m` exist for every real `h`, and `m` is the same for all boundary values in
`[-1, 1]`. -/
theorem equation_of_state (Δ : ℝ)
    (hmoments : ZeroFieldMoments criticalCorr Δ)
    (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling)) :
    ∃ (P m : ℝ → ℝ) (μ : Measure ℝ) (M : ℝ), 0 < M ∧
      -- the thermodynamic limits
      (∀ h, Tendsto (fun n => pressureBox criticalCoupling n h) atTop (𝓝 (P h))) ∧
      (∀ h, ∀ τ : ℕ → Site → ℝ, (∀ n x, |τ n x| ≤ 1) →
        Tendsto (fun n => boxMean criticalCoupling (cube n)
          (fun x => h + boundaryField criticalCoupling (cube n) (τ n) x) 0) atTop (𝓝 (m h))) ∧
      (∀ h, HasDerivAt P (m h) h) ∧
      -- (1.4) with all derivatives
      (∀ j : ℕ,
        TendstoLocallyUniformlyOn
          (fun R => iteratedDeriv j fun t => bScale criticalScale R * m (t / criticalScale R))
          (iteratedDeriv j fun t => M * t ^ pExp Δ) atTop (Ioi 0) ∧
        TendstoLocallyUniformlyOn
          (fun R => iteratedDeriv j fun t => R ^ 3 * (P (t / criticalScale R) - P 0))
          (iteratedDeriv j fun t => M / (1 + pExp Δ) * t ^ (1 + pExp Δ)) atTop (Ioi 0)) ∧
      -- regular variation
      (∀ t, 0 < t → Tendsto (fun h => m (t * h) / m h) (𝓝[>] 0) (𝓝 (t ^ pExp Δ))) ∧
      -- the zeros of the finite partition functions
      (∀ n h, ((partitionFn (fun u v : cube n => coupling criticalCoupling u v) fun _ => h : ℝ) : ℂ)
        = Real.exp ((cube n).card * h)
          * (zeroPolynomial criticalCoupling (cube n)).eval (Real.exp (-2 * h) : ℂ)) ∧
      (∀ n, (zeroPolynomial criticalCoupling (cube n)).roots.card = (cube n).card) ∧
      (∀ n, ∀ w ∈ (zeroPolynomial criticalCoupling (cube n)).roots, ‖w‖ = 1) ∧
      -- the thermodynamic measure of the zeros and its scaling
      IsProbabilityMeasure μ ∧ μ (Icc 0 1)ᶜ = 0 ∧
      (∀ F : ℝ → ℝ, Continuous F →
        Tendsto (fun n => zeroAverage criticalCoupling (cube n) F) atTop (𝓝 (∫ x, F x ∂μ))) ∧
      ∀ u : ℝ, 0 < u →
        Tendsto (fun R => R ^ 3 * μ.real (Icc 0 (u / criticalScale R ^ 2))) atTop
          (𝓝 (M * Real.sin (Real.pi * alphaExp Δ) / (Real.pi * alphaExp Δ) * u ^ alphaExp Δ)) := by
  have hβ := criticalCoupling_nonneg
  obtain ⟨P, m, μ, M, hM, hP, hm, hder, hall, hrv, hμ, hsupp, hweak, hcount⟩ :=
    equation_of_state_at hβ Δ hmoments hplus
  exact ⟨P, m, μ, M, hM, hP, hm, hder, hall, hrv, fun n h => partitionFn_eq_eval _ _ h,
    fun n => card_roots_zeroPolynomial _ _, fun n w hw => norm_of_mem_roots hβ _ hw,
    hμ, hsupp, hweak, hcount⟩

end IsingMag

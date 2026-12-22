-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.SmallBalls
public import IsingMag.Lattice.StrictMoment
public import IsingMag.Lattice.TimeMarginal
public import IsingMag.Paper.AmplitudeRatios

/-!
# Corollary 8.2 for the critical Ising model on `ℤ³`

The limiting ratio of the two correlation lengths is strictly less than one.  The hypotheses are
printed results of T. C. Huang, Hexagon 2612.02399v1, on the model at its critical coupling.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

/-- **Corollary 8.2.**  Given the printed results in the hypotheses, the limit of `ξ₂(h) / ξ_exp(h)`
as `h ↓ 0`, which exists by Corollary 7.1, lies strictly between zero and one. -/
theorem length_ratio_lt_one (Δ : ℝ)
    (hlimit : ZeroFieldLimit criticalCorr Δ)
    (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hpair : PairAverageBound criticalCorr) (hratio : AverageRatioBound criticalCorr)
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hosc : OscillationBound criticalCoupling (cubeAverage criticalCorr)) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      Tendsto (fun h : ℝ => secondMomentLength h / expLength h) (𝓝[>] 0) (𝓝 q) := by
  have hin : CriticalInputs Δ := ⟨hlimit, hplus, hpair, hratio, hodds, hosc⟩
  have hmom := moment_convergence hin
  have heuc := euclidean_invariance hin
  have hbounds := pair_bounds hin (pair_decay hin)
  obtain ⟨M, m₁, Γ, -, hm₁, -, hgap, hΓ, huniq, hmass, hint, hpos, -, hlim⟩ :=
    amplitude_ratios Δ hlimit hplus hpair hratio hodds hosc
  have := hΓ.finite
  -- the strict inequality for the second moment
  have hlt := second_moment_lt hm₁ (fun L => huniq _ (hΓ.map_isometry hmom heuc L)) hint
    (fun s u hs hu => timeTail_le hΓ hmom heuc hgap hs hu) (exists_ball_lower hin hmom hbounds hΓ)
  rw [hmass] at hlt
  set I : ℝ := ∫ v : Space, ‖v‖ ^ 2 ∂Γ with hI
  set N : ℝ := M * pExp Δ with hN
  have hN0 : 0 < N := by
    by_contra h
    have h1 : 6 / m₁ ^ 2 * N ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  refine ⟨m₁ * √(I / (6 * N)), by positivity, ?_, hlim⟩
  have h2 : I / (6 * N) < (1 / m₁) ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]
    calc I < 6 / m₁ ^ 2 * N := hlt
      _ = (1 / m₁) ^ 2 * (6 * N) := by ring
  have h3 : √(I / (6 * N)) < 1 / m₁ := (Real.sqrt_lt' (by positivity)).mpr h2
  calc m₁ * √(I / (6 * N)) < m₁ * (1 / m₁) := mul_lt_mul_of_pos_left h3 hm₁
    _ = 1 := mul_one_div_cancel hm₁.ne'

end IsingMag

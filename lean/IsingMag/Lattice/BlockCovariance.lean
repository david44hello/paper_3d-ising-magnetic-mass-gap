-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.BlockMajorant
public import IsingMag.Lattice.BlockSteps
public import IsingMag.Lattice.LimitCovariance
public import IsingMag.Lattice.LimitLaw
public import IsingMag.Lattice.UniformMixing

/-!
# Decay of the covariances of block spins at the rate of the mass gap, (6.2)

For `|z| ≤ B R` the covariance of the block spins about `0` and `z` is at most a constant times the
covariance of a radial smear and its translate by one of finitely many vectors, and these converge
to the covariances in the continuum, which decay at the rate of the gap.  For `|z| ≥ B R` with `B`
large the bound (1.3) for the pair covariance is enough.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-- (6.2), from the bounds (1.3) for the pair covariance. -/
theorem block_decay_of_pairBounds {Δ : ℝ} (hin : CriticalInputs Δ) (hbounds : PairBounds) {t : ℝ}
    (ht : 0 < t) {m : ℝ} (hm : 0 < m) (hgap : HasMassGap (magneticLimit t) m) {lam : ℝ}
    (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 4) : BlockDecay t m lam := by
  have hmom := moment_convergence hin
  have heuc := euclidean_invariance hin
  obtain ⟨C₁, hC₁, hlimit⟩ := exists_limitCov_decay
    (isReflectionLaw_limit hin (law_convergence hin) heuc t) hmom heuc hm hgap
  obtain ⟨κ, hκ, hnear⟩ := exists_block_le_smear hin hlam hlam1
  obtain ⟨c, C₂, hc, hC₂, hfar⟩ := exists_block_far hin hbounds ht hlam hlam1
  refine ⟨κ * (2 * C₁) + 1, by positivity, fun r hr => ?_⟩
  have hexp := Real.exp_pos (-(m * r))
  -- beyond the distance `B` the bound for pairs is enough
  obtain ⟨B, hB4, hB⟩ : ∃ B : ℝ, 4 ≤ B ∧ C₂ * Real.exp (-(c * (B / 2))) ≤ Real.exp (-(m * r)) := by
    have h1 : Tendsto (fun B : ℝ => C₂ * Real.exp (-(c * (B / 2)))) atTop (𝓝 (C₂ * 0)) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_).const_mul C₂
      exact (tendsto_id.atTop_div_const two_pos).const_mul_atTop hc
    rw [mul_zero] at h1
    obtain ⟨B, h2, h3⟩ := ((h1.eventually_lt_const hexp).and (eventually_ge_atTop 4)).exists
    exact ⟨B, h3, h2.le⟩
  -- finitely many vectors for the bounded distances
  have hcompact : IsCompact (Metric.closedBall (0 : Space) B ∩ {v | r ≤ ‖v‖}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨V, hV, hVfin, hcover⟩ := hcompact.finite_cover_balls (one_half_pos (α := ℝ))
  have hconv : ∀ᶠ R : ℝ in atTop, ∀ v ∈ V,
      covar criticalCoupling (constField (t / criticalScale R))
        (fun σ => blockField (criticalScale R) R σ radialTest)
        (fun σ => blockField (criticalScale R) R σ (pullTest (translation v) radialTest))
        < 2 * C₁ * Real.exp (-(m * r)) := by
    refine (eventually_all_finite hVfin).mpr fun v hv => ?_
    refine (tendsto_covar_smear hmom t _ _).eventually_lt_const ((hlimit v).trans_lt ?_)
    have h1 : Real.exp (-(m * ‖v‖)) ≤ Real.exp (-(m * r)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (hV hv).2 hm.le
    have h2 := mul_le_mul_of_nonneg_left h1 hC₁.le
    have h3 := mul_pos hC₁ hexp
    linarith
  filter_upwards [hconv, hfar, eventually_ge_atTop (max 1 lam⁻¹)] with R hRV hRfar hR z hz
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hnorm : ‖scaled R z‖ = siteNorm z / R := norm_scaled hR0 z
  have hzr : r ≤ ‖scaled R z‖ := by rwa [hnorm, le_div_iff₀ hR0]
  rcases le_or_gt ‖scaled R z‖ B with hzB | hzB
  · obtain ⟨v, hvV, hv⟩ := mem_iUnion₂.mp (hcover ⟨by simpa using hzB, hzr⟩)
    rw [Metric.mem_ball, dist_eq_norm] at hv
    refine (hnear R ((le_max_right _ _).trans hR) _ z v hv.le).trans ?_
    calc _ ≤ κ * (2 * C₁ * Real.exp (-(m * r))) :=
          mul_le_mul_of_nonneg_left (hRV v hvV).le hκ.le
      _ ≤ (κ * (2 * C₁) + 1) * Real.exp (-(m * r)) := by linarith
  · have h1 : B / 2 ≤ ‖z‖ / R := by linarith [norm_scaled_le hR0 z]
    have h2 : 2 * R ≤ ‖z‖ := by
      rw [← le_div_iff₀ hR0]
      linarith
    refine (hRfar z h2).trans ?_
    calc C₂ * Real.exp (-(c * (‖z‖ / R))) ≤ C₂ * Real.exp (-(c * (B / 2))) := by gcongr
      _ ≤ Real.exp (-(m * r)) := hB
      _ ≤ (κ * (2 * C₁) + 1) * Real.exp (-(m * r)) :=
          le_mul_of_one_le_left hexp.le (by linarith [mul_pos hκ (mul_pos two_pos hC₁)])

/-- **Decay of the block covariances (6.2)** at the rate of the mass gap of the continuum field. -/
theorem block_decay {Δ : ℝ} (hin : CriticalInputs Δ) {t : ℝ} (ht : 0 < t) {m : ℝ} (hm : 0 < m)
    (hgap : HasMassGap (magneticLimit t) m) {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 4) :
    BlockDecay t m lam :=
  block_decay_of_pairBounds hin (pair_bounds hin (pair_decay hin)) ht hm hgap hlam hlam1

end IsingMag

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.CovarianceRotation
public import IsingMag.Lattice.PairBounds

/-!
# Lower bound for the covariance measure of small balls

The covariance measure `Γ` of the magnetic field at `t = 1` gives a ball of radius `r ≤ 1` about the
origin at least the mass `c r^(2 - ε)`.  The variance of a smear with a bump `f` of radius `r / 2`
is at most a constant times `r³ Γ(B_r)`, since the autocorrelation of `f` lives on the ball of
radius `r`.  On the lattice it is at least a constant times `r⁶ r^(-(1 + ε))` by the lower bound of
(1.3).
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ContDiff

namespace IsingMag

/-! ### The averages at a smaller radius -/

/-- The averages decrease at least like the power `-(1 + ε)`. -/
theorem AvgBounds.avg_le_rpow_mul {β ε K : ℝ} (hA : AvgBounds β ε K) (hβ : 0 ≤ β) {r R n : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hn : 1 ≤ n) (hnR : n ≤ r * R) :
    avg β ⌊R⌋₊ ≤ 512 * K ^ 2 * r ^ (1 + ε) * ravg β n := by
  have hK := hA.K_pos hβ
  have hrR : 1 ≤ r * R := hn.trans hnR
  have hR0 : 0 < R := by
    by_contra h
    nlinarith [not_lt.mp h]
  have hRR : r * R ≤ R := mul_le_of_le_one_left hR0.le hr1
  have hR1 : 1 ≤ R := hrR.trans hRR
  have f1 : 1 ≤ ⌊r * R⌋₊ := (Nat.one_le_floor_iff _).mpr hrR
  have f2 : ⌊r * R⌋₊ ≤ ⌊R⌋₊ := Nat.floor_mono hRR
  have f3 : (0 : ℝ) < ⌊R⌋₊ := by exact_mod_cast lt_of_lt_of_le one_pos (f1.trans f2)
  have hq : (⌊r * R⌋₊ : ℝ) / ⌊R⌋₊ ≤ 2 * r := by
    rw [div_le_iff₀ f3]
    calc (⌊r * R⌋₊ : ℝ) ≤ r * R := Nat.floor_le (by positivity)
      _ ≤ r * (2 * ⌊R⌋₊) := mul_le_mul_of_nonneg_left (floor_ge_half hR1) hr.le
      _ = 2 * r * ⌊R⌋₊ := by ring
  have hε := hA.eps_pos
  have hpow : ((⌊r * R⌋₊ : ℝ) / ⌊R⌋₊) ^ (1 + ε) ≤ 4 * r ^ (1 + ε) := by
    refine (Real.rpow_le_rpow (by positivity) hq (by linarith)).trans ?_
    rw [Real.mul_rpow two_pos.le hr.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)
    calc (2 : ℝ) ^ (1 + ε) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hA.eps_le])
      _ = 4 := by norm_num
  have hp := Real.rpow_pos_of_pos hr (1 + ε)
  calc avg β ⌊R⌋₊
      ≤ K * ((⌊r * R⌋₊ : ℝ) / ⌊R⌋₊) ^ (1 + ε) * avg β ⌊r * R⌋₊ := hA.decay _ _ f1 f2
    _ ≤ K * (4 * r ^ (1 + ε)) * (8 * (16 * K * ravg β n)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow hK.le) ?_ (avg_pos hβ f1).le
          (by positivity)
        exact (avg_le_ravg hβ hrR).trans
          (mul_le_mul_of_nonneg_left (hA.ravg_le hβ hn hnR) (by norm_num))
    _ = 512 * K ^ 2 * r ^ (1 + ε) * ravg β n := by ring

/-! ### The variance of a smear with a small support -/

/-- The variance of a nonnegative smear with support in the ball of radius `r / 2` is at least a
constant times `r^(-(1 + ε))` times the square of the integral of the test. -/
theorem exists_small_variance_lower {Δ : ℝ} (hin : CriticalInputs Δ) (hmom : MomentConvergence)
    (hbounds : PairBounds) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ f : 𝓢(Space, ℝ), HasCompactSupport f →
      (∀ x, f x ≠ 0 → ‖x‖ ≤ r / 2) → (∀ x, 0 ≤ f x) → 0 < ∫ x, f x →
        c / r ^ (1 + ε) * (∫ x, f x) ^ 2 ≤ limitCov 1 f f := by
  have hβ := criticalCoupling_nonneg
  have hplus := hin.tendsto_plus
  obtain ⟨c, C, R₀, hc, hC, hb⟩ := hbounds 1 1 one_pos le_rfl
  obtain ⟨ε, K, hA⟩ := exists_avgBounds hβ hin.pair hin.ratio
  have hK : 0 < K := hA.K_pos hβ
  obtain ⟨C₃, hC₃, hscale⟩ := hA.exists_blockScale_sq_le hβ
  refine ⟨c * Real.exp (-C) / (512 * K ^ 2) / C₃ / 4, ε, by positivity, hA.eps_pos,
    fun r hr hr1 f hf hfr hf0 hfi => ?_⟩
  set I : ℝ := ∫ x, f x with hI
  have hp := Real.rpow_pos_of_pos hr (1 + ε)
  have hsumf := (tendsto_riemann (test_schwartz f)).eventually_const_lt (half_lt_self hfi)
  refine ge_of_tendsto (tendsto_covar_smear hmom 1 f f) ?_
  filter_upwards [eventually_ge_atTop (max R₀ (1 / r)), hsumf] with R hR hSf
  have hR0 : R₀ ≤ R := (le_max_left _ _).trans hR
  have hrR : 1 ≤ r * R := by
    have h := (div_le_iff₀ hr).mp ((le_max_right _ _).trans hR)
    linarith
  have hR1 : 1 ≤ R := ((one_le_div hr).mpr hr1).trans ((le_max_right _ _).trans hR)
  have hRpos : 0 < R := by linarith
  have hs : 0 < criticalScale R := blockScale_pos hβ hR1
  have hsq : criticalScale R ^ 2 ≤ C₃ * (R ^ 6 * avg criticalCoupling ⌊R⌋₊) := hscale R hR1
  have ha := avg_pos hβ (Nat.le_floor (by simpa using hR1) : 1 ≤ ⌊R⌋₊)
  set s := criticalScale R with hsdef
  set A := testSites f R with hAdef
  have h1 : (fun σ => blockField s R σ f) = linearSum A fun z => s⁻¹ * f (scaled R z) :=
    funext fun σ => blockField_eq_sum s hR1 σ hf subset_rfl
  rw [h1, covar_linearSum_linearSum hβ hplus]
  have hsite : ∀ {z : Site}, z ∈ A → ‖z‖ ≤ r / 2 * R := fun {z} hz => by
    have hz1 := hfr _ ((mem_testSites hf hRpos).mp hz)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Int.norm_eq_abs, abs_scaled_apply hRpos, mul_comm]
    exact mul_le_mul_of_nonneg_right (((Real.norm_eq_abs _).symm.trans_le
      (PiLp.norm_apply_le (scaled R z) i)).trans hz1) hRpos.le
  set κ : ℝ := c * Real.exp (-C) / (512 * K ^ 2) / r ^ (1 + ε) * avg criticalCoupling ⌊R⌋₊ with hκ
  have hpair : ∀ x ∈ A, ∀ y ∈ A, κ ≤ covar criticalCoupling (constField (1 / s))
      (fun σ => spin (σ 0)) (fun σ => spin (σ (y - x))) := fun x hx y hy => by
    have hnear : max 1 ‖y - x‖ ≤ r * R :=
      max_le hrR ((norm_sub_le y x).trans (by linarith [hsite hx, hsite hy]))
    have hnear' : max 1 ‖y - x‖ ≤ R := hnear.trans (mul_le_of_le_one_left hRpos.le hr1)
    have h3 := (hb 1 R (by simp) (by simp) hR0 (y - x)).1
    rw [min_eq_left hnear'] at h3
    refine le_trans ?_ h3
    have h4 := hA.avg_le_rpow_mul hβ hr hr1 (le_max_left 1 ‖y - x‖) hnear
    have h5 : avg criticalCoupling ⌊R⌋₊ / (512 * K ^ 2 * r ^ (1 + ε))
        ≤ realAverage criticalCorr (max 1 ‖y - x‖) := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact h4
    have h7 : Real.exp (-C) ≤ Real.exp (-(C * max 1 ‖y - x‖ / R)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff, div_le_iff₀ hRpos]
      exact mul_le_mul_of_nonneg_left hnear' hC.le
    calc κ = c * (avg criticalCoupling ⌊R⌋₊ / (512 * K ^ 2 * r ^ (1 + ε))) * Real.exp (-C) := by
          rw [hκ]; field_simp
      _ ≤ c * realAverage criticalCorr (max 1 ‖y - x‖)
          * Real.exp (-(C * max 1 ‖y - x‖ / R)) := by
        have h8 : 0 ≤ realAverage criticalCorr (max 1 ‖y - x‖) := le_trans (by positivity) h5
        gcongr
  have hfs : 0 ≤ s⁻¹ := (inv_pos.mpr hs).le
  have hlow : ∑ x ∈ A, ∑ y ∈ A, s⁻¹ * f (scaled R x) * (s⁻¹ * f (scaled R y)) * κ
      ≤ ∑ x ∈ A, ∑ y ∈ A, s⁻¹ * f (scaled R x) * (s⁻¹ * f (scaled R y))
        * covar criticalCoupling (constField (1 / s)) (fun σ => spin (σ 0))
          fun σ => spin (σ (y - x)) :=
    Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_left (hpair x hx y hy)
        (mul_nonneg (mul_nonneg hfs (hf0 _)) (mul_nonneg hfs (hf0 _)))
  refine le_trans ?_ hlow
  have hfactor : ∑ x ∈ A, ∑ y ∈ A, s⁻¹ * f (scaled R x) * (s⁻¹ * f (scaled R y)) * κ
      = s⁻¹ * s⁻¹ * κ * ((∑ x ∈ A, f (scaled R x)) * ∑ y ∈ A, f (scaled R y)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have htsum : ∑' z : Site, f (scaled R z) = ∑ z ∈ A, f (scaled R z) :=
    tsum_eq_sum fun z hz => by
      by_contra h
      exact hz ((mem_testSites hf hRpos).mpr h)
  rw [htsum, lt_div_iff₀ (by positivity)] at hSf
  rw [hfactor]
  have hκ0 : 0 < κ := by positivity
  have hinv : 1 / C₃ ≤ s⁻¹ * s⁻¹ * (R ^ 6 * avg criticalCoupling ⌊R⌋₊) := by
    rw [div_le_iff₀ hC₃, ← mul_inv, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc 1 * (s * s) = s ^ 2 := by ring
      _ ≤ C₃ * (R ^ 6 * avg criticalCoupling ⌊R⌋₊) := hsq
      _ = R ^ 6 * avg criticalCoupling ⌊R⌋₊ * C₃ := by ring
  calc c * Real.exp (-C) / (512 * K ^ 2) / C₃ / 4 / r ^ (1 + ε) * I ^ 2
      = c * Real.exp (-C) / (512 * K ^ 2) / r ^ (1 + ε) * (I / 2 * (I / 2)) * (1 / C₃) := by
        field_simp
        ring
    _ ≤ c * Real.exp (-C) / (512 * K ^ 2) / r ^ (1 + ε) * (I / 2 * (I / 2))
        * (s⁻¹ * s⁻¹ * (R ^ 6 * avg criticalCoupling ⌊R⌋₊)) := by gcongr
    _ = s⁻¹ * s⁻¹ * κ * ((I / 2 * R ^ 3) * (I / 2 * R ^ 3)) := by rw [hκ]; ring
    _ ≤ s⁻¹ * s⁻¹ * κ * ((∑ x ∈ A, f (scaled R x)) * ∑ y ∈ A, f (scaled R y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hSf.le hSf.le (by positivity)
          (Finset.sum_nonneg fun _ _ => hf0 _)) (by positivity)

/-! ### Balls -/

/-- The variance of a smear with values in `[0, 1]` and support in the ball of radius `r / 2` is at
most its integral times the mass of the ball of radius `r`. -/
theorem limitCov_le_ball {Γ : Measure Space} (hΓ : IsCovarianceMeasure (magneticLimit 1) Γ)
    (hmom : MomentConvergence) {r : ℝ} {f : 𝓢(Space, ℝ)} (hf : HasCompactSupport f)
    (hfr : ∀ x, f x ≠ 0 → ‖x‖ ≤ r / 2) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    limitCov 1 f f ≤ (∫ x, f x) * Γ.real (Metric.closedBall 0 r) := by
  have := hΓ.finite
  have hint : Integrable f := f.continuous.integrable_of_hasCompactSupport hf
  rw [limitCov_eq_integral hmom hΓ]
  have hle : ∀ v : Space, ∫ u : Space, f u * f (u + v)
      ≤ (Metric.closedBall (0 : Space) r).indicator (fun _ => ∫ x, f x) v := fun v => by
    by_cases hv : v ∈ Metric.closedBall (0 : Space) r
    · rw [indicator_of_mem hv]
      refine integral_mono_of_nonneg (Eventually.of_forall fun u => mul_nonneg (hf0 _) (hf0 _)) hint
        (Eventually.of_forall fun u => mul_le_of_le_one_right (hf0 _) (hf1 _))
    · rw [indicator_of_notMem hv]
      refine (integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)).le
      by_contra h
      have h1 : f u ≠ 0 := left_ne_zero_of_mul h
      have h2 : f (u + v) ≠ 0 := right_ne_zero_of_mul h
      refine hv ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖v‖ = ‖(u + v) - u‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖u + v‖ + ‖u‖ := norm_sub_le _ _
        _ ≤ r / 2 + r / 2 := add_le_add (hfr _ h2) (hfr _ h1)
        _ = r := by ring
  have hmeas : MeasurableSet (Metric.closedBall (0 : Space) r) :=
    Metric.isClosed_closedBall.measurableSet
  calc ∫ v : Space, (∫ u : Space, f u * f (u + v)) ∂Γ
      ≤ ∫ v : Space, (Metric.closedBall (0 : Space) r).indicator (fun _ => ∫ x, f x) v ∂Γ :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun v => integral_nonneg fun u => mul_nonneg (hf0 _) (hf0 _))
          ((integrable_const _).indicator hmeas) (Eventually.of_forall hle)
    _ = (∫ x, f x) * Γ.real (Metric.closedBall 0 r) := by
        rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_comm]

/-- **Small balls are heavy.**  The covariance measure at `t = 1` gives the ball of radius `r ≤ 1`
at least the mass `c r^(2 - ε)`. -/
theorem exists_ball_lower {Δ : ℝ} (hin : CriticalInputs Δ) (hmom : MomentConvergence)
    (hbounds : PairBounds) {Γ : Measure Space} (hΓ : IsCovarianceMeasure (magneticLimit 1) Γ) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      c * r ^ (2 - ε) ≤ Γ.real (Metric.closedBall 0 r) := by
  obtain ⟨c, ε, hc, hε, hlow⟩ := exists_small_variance_lower hin hmom hbounds
  set unitVol : ℝ := (volume : Measure Space).real (Metric.ball 0 1) with hunitVol
  have hunitVol0 : 0 < unitVol := by
    rw [hunitVol, measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨c * (unitVol / 64), ε, by positivity, hε, fun r hr hr1 => ?_⟩
  let bump : ContDiffBump (0 : Space) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsupp : HasCompactSupport (bump : Space → ℝ) := bump.hasCompactSupport
  have hsmooth : ContDiff ℝ ∞ (bump : Space → ℝ) := bump.contDiff
  let f : 𝓢(Space, ℝ) := hsupp.toSchwartzMap hsmooth
  have hfr : ∀ x, f x ≠ 0 → ‖x‖ ≤ r / 2 := fun x hx => by
    by_contra h
    refine hx (bump.zero_of_le_dist ?_)
    rw [dist_zero_right]
    exact (not_le.mp h).le
  have hf0 : ∀ x, 0 ≤ f x := fun x => bump.nonneg
  have hf1 : ∀ x, f x ≤ 1 := fun x => bump.le_one
  have hI : (r / 4) ^ 3 * unitVol ≤ ∫ x, f x := by
    have h1 := bump.measure_closedBall_le_integral (volume : Measure Space)
    rw [Measure.addHaar_real_closedBall _ _ (by positivity : (0 : ℝ) ≤ r / 4)] at h1
    have h2 : Module.finrank ℝ Space = 3 := by simp
    rw [h2] at h1
    exact h1
  have hI0 : 0 < ∫ x, f x := lt_of_lt_of_le (by positivity) hI
  have h1 := (hlow r hr hr1 f hsupp hfr hf0 hI0).trans (limitCov_le_ball hΓ hmom hsupp hfr hf0 hf1)
  have hp := Real.rpow_pos_of_pos hr (1 + ε)
  have h2 : c / r ^ (1 + ε) * (∫ x, f x) ≤ Γ.real (Metric.closedBall 0 r) := by
    refine le_of_mul_le_mul_left ?_ hI0
    calc (∫ x, f x) * (c / r ^ (1 + ε) * ∫ x, f x) = c / r ^ (1 + ε) * (∫ x, f x) ^ 2 := by ring
      _ ≤ _ := h1
  refine le_trans ?_ h2
  have h3 : r ^ (2 - ε) = r ^ 3 / r ^ (1 + ε) := by
    rw [show 2 - ε = ((3 : ℕ) : ℝ) - (1 + ε) by push_cast; ring, Real.rpow_sub hr,
      Real.rpow_natCast]
  calc c * (unitVol / 64) * r ^ (2 - ε) = c / r ^ (1 + ε) * ((r / 4) ^ 3 * unitVol) := by
        rw [h3]; ring
    _ ≤ c / r ^ (1 + ε) * ∫ x, f x := mul_le_mul_of_nonneg_left hI (by positivity)

end IsingMag

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.CovarianceRotation
public import IsingMag.Lattice.StrictMoment

/-!
# The tails of the first marginal of the covariance measure

The gap `m` of the magnetic field gives `Γ{v₁ > s + u} ≤ exp (-m u) Γ{v₁ > s}` for `s, u ≥ 0`.

* `autoBump B`: the convolution square of an even bump on the line.
* `productTest B c L`: the test `B(x₁ - c) B(x₂ / L) B(x₃ / L)`.  The covariance of its reflection
  and its shift is an integral of a product of three functions of the coordinates.
* `integral_autoBump_shift_le`: the limit `L → ∞` of the sharp gap bound.
* `timeTail_le`: the integral over the position of the bump, and the limit of a small bump.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ContDiff ENNReal

namespace IsingMag

theorem continuous_coord (i : Fin 3) : Continuous fun v : Space => v i := by fun_prop

theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun v : Space => v i := by fun_prop

/-! ### The convolution square of a bump on the line -/

section Bump

variable (B : ContDiffBump (0 : ℝ))

/-- The convolution square of a bump. -/
noncomputable def autoBump (x : ℝ) : ℝ := ∫ y : ℝ, B y * B (x - y)

theorem autoBump_nonneg (x : ℝ) : 0 ≤ autoBump B x :=
  integral_nonneg fun _ => mul_nonneg B.nonneg B.nonneg

theorem autoBump_le (x : ℝ) : autoBump B x ≤ ∫ y : ℝ, B y :=
  integral_mono_of_nonneg (Eventually.of_forall fun _ => mul_nonneg B.nonneg B.nonneg) B.integrable
    (Eventually.of_forall fun _ => mul_le_of_le_one_right B.nonneg B.le_one)

theorem continuous_autoBump : Continuous (autoBump B) := by
  refine continuous_of_dominated (bound := fun y => B y) (fun x => ?_) (fun x => ?_) B.integrable
    (Eventually.of_forall fun y => ?_)
  · exact (B.continuous.mul
      (B.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg B.nonneg B.nonneg)]
    exact mul_le_of_le_one_right B.nonneg B.le_one
  · exact continuous_const.mul (B.continuous.comp (continuous_id.sub continuous_const))

theorem autoBump_eq_zero {x : ℝ} (hx : 2 * B.rOut ≤ |x|) : autoBump B x = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  rcases le_or_gt B.rOut |y| with h | h
  · have h1 : B y = 0 := B.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
    simp [h1]
  · have h1 : B (x - y) = 0 := B.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero]
      linarith [abs_sub_abs_le_abs_sub x y])
    simp [h1]

theorem autoBump_zero_pos : 0 < autoBump B 0 := by
  have h0 : B 0 = 1 := B.one_of_mem_closedBall (Metric.mem_closedBall_self B.rIn_pos.le)
  have hcont : Continuous fun y : ℝ => B y * B (0 - y) :=
    B.continuous.mul (B.continuous.comp (continuous_const.sub continuous_id))
  refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero B.hasCompactSupport.mul_right
    (fun _ => mul_nonneg B.nonneg B.nonneg) (x := 0) ?_
  rw [sub_zero, h0]
  norm_num

/-- The total mass of the convolution square. -/
noncomputable def autoMass : ℝ≥0∞ := ∫⁻ x : ℝ, ENNReal.ofReal (autoBump B x)

theorem autoMass_ne_zero_top : autoMass B ≠ 0 ∧ autoMass B ≠ ⊤ := by
  have hcs : HasCompactSupport (autoBump B) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (2 * B.rOut)) fun x hx => by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hx
      exact autoBump_eq_zero B hx.le
  have hint : Integrable (autoBump B) := (continuous_autoBump B).integrable_of_hasCompactSupport hcs
  have hpos : 0 < ∫ x, autoBump B x :=
    (continuous_autoBump B).integral_pos_of_hasCompactSupport_nonneg_nonzero hcs (autoBump_nonneg B)
      (autoBump_zero_pos B).ne'
  rw [autoMass, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall (autoBump_nonneg B))]
  exact ⟨(ENNReal.ofReal_pos.mpr hpos).ne', ENNReal.ofReal_ne_top⟩

/-! ### The product test -/

/-- The factors of the product test. -/
noncomputable def testFactor (c L : ℝ) (i : Fin 3) (y : ℝ) : ℝ :=
  if i = 0 then B (y - c) else B (y / L)

theorem contDiff_testFactor (c L : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (testFactor B c L i) := by
  unfold testFactor
  split_ifs
  · exact B.contDiff.comp (contDiff_id.sub contDiff_const)
  · exact B.contDiff.comp (contDiff_id.div_const L)

theorem testFactor_eq_zero {c L : ℝ} (hL : 0 < L) {i : Fin 3} {y : ℝ}
    (hy : |c| + B.rOut + L * B.rOut ≤ |y|) : testFactor B c L i y = 0 := by
  have hr := B.rOut_pos
  unfold testFactor
  split_ifs
  · refine B.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero]
    linarith [abs_sub_abs_le_abs_sub y c, mul_pos hL hr]
  · refine B.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hL, le_div_iff₀ hL]
    linarith [abs_nonneg c]

/-- The product `B(x₁ - c) B(x₂ / L) B(x₃ / L)`. -/
noncomputable def productProfile (c L : ℝ) (x : Space) : ℝ := ∏ i, testFactor B c L i (x i)

theorem contDiff_productProfile (c L : ℝ) : ContDiff ℝ ∞ (productProfile B c L) :=
  contDiff_prod fun i _ => (contDiff_testFactor B c L i).comp (contDiff_coord i)

theorem hasCompactSupport_productProfile (c : ℝ) {L : ℝ} (hL : 0 < L) :
    HasCompactSupport (productProfile B c L) := by
  set ρ : ℝ := |c| + B.rOut + L * B.rOut with hρ
  have hρ0 : 0 ≤ ρ := by
    have := B.rOut_pos
    positivity
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) (2 * ρ)) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  by_contra h
  have h1 : ∀ i, |x i| ≤ ρ := fun i => by
    by_contra h2
    exact h (Finset.prod_eq_zero (Finset.mem_univ i) (testFactor_eq_zero B hL (not_le.mp h2).le))
  refine absurd hx (not_lt.mpr ?_)
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 3, ρ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h1 i) 2
    _ = 3 * ρ ^ 2 := by simp
    _ ≤ (2 * ρ) ^ 2 := by nlinarith [sq_nonneg ρ]

/-- The product test. -/
noncomputable def productTest (c : ℝ) {L : ℝ} (hL : 0 < L) : 𝓢(Space, ℝ) :=
  (hasCompactSupport_productProfile B c hL).toSchwartzMap (contDiff_productProfile B c L)

theorem tsupport_productTest {c L : ℝ} (hL : 0 < L) (hc : B.rOut < c) :
    tsupport (productTest B c hL) ⊆ {x | 0 < x 0} := by
  have h1 : tsupport (productTest B c hL) ⊆ {x : Space | c - B.rOut ≤ x 0} := by
    refine closure_minimal (fun x hx => ?_)
      (isClosed_le continuous_const (continuous_coord 0))
    by_contra h
    refine hx ?_
    change ∏ i, testFactor B c L i (x i) = 0
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) ?_
    have h2 : x 0 < c - B.rOut := not_le.mp h
    rw [testFactor, ite_eq_left rfl]
    refine B.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero]
    linarith [neg_abs_le (x 0 - c)]
  intro x hx
  have h2 : c - B.rOut ≤ x 0 := h1 hx
  change 0 < x 0
  linarith

/-- The autocorrelation in the time coordinate. -/
theorem integral_time_factor (c s w : ℝ) :
    ∫ y : ℝ, B (-y - c) * B (y + w - s - c) = autoBump B (w - s - 2 * c) := by
  have h := integral_sub_left_eq_self (fun y : ℝ => B y * B (w - s - 2 * c - y)) volume (-c)
  rw [autoBump, ← h]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change B (-y - c) * B (y + w - s - c) = B (-c - y) * B (w - s - 2 * c - (-c - y))
  congr 2 <;> ring

/-- The autocorrelation in a space coordinate. -/
theorem integral_space_factor {L : ℝ} (hL : 0 < L) (w : ℝ) :
    ∫ y : ℝ, B (y / L) * B ((y + w) / L) = L * autoBump B (w / L) := by
  have h := Measure.integral_comp_div (fun y : ℝ => B y * B (w / L - y)) (-L)
  rw [abs_neg, abs_of_pos hL, smul_eq_mul] at h
  rw [autoBump, ← h]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h1 : y / -L = -(y / L) := div_neg _
  have h2 : w / L - -(y / L) = (y + w) / L := by ring
  simp only [h1, h2, B.neg]

/-- The autocorrelation of the product test between a reflection and a shift. -/
theorem integral_productTest (c s : ℝ) {L : ℝ} (hL : 0 < L) (v : Space) :
    ∫ u : Space, pullTest timeReflection (productTest B c hL) u
        * pullTest (timeShift s) (productTest B c hL) (u + v)
      = autoBump B (v 0 - s - 2 * c) * (L * autoBump B (v 1 / L)) * (L * autoBump B (v 2 / L)) := by
  let factor : Fin 3 → ℝ → ℝ := fun i y =>
    testFactor B c L i (if i = 0 then -y else y)
      * testFactor B c L i (y + v i - if i = 0 then s else 0)
  have h1 : ∀ u : Space, pullTest timeReflection (productTest B c hL) u
      * pullTest (timeShift s) (productTest B c hL) (u + v) = ∏ i, factor i (u i) := fun u => by
    change (∏ i, testFactor B c L i (timeReflection u i))
      * (∏ i, testFactor B c L i (timeShift s (u + v) i)) = _
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [timeReflection_coord, timeShift_coord]
    rfl
  simp only [h1]
  have h2 := (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
    (fun y : Fin 3 → ℝ => ∏ i, factor i (y i))
  refine h2.trans ?_
  rw [integral_fintype_prod_volume_eq_prod, Fin.prod_univ_three]
  have h3 : ∫ y : ℝ, factor 0 y = autoBump B (v 0 - s - 2 * c) := by
    rw [← integral_time_factor]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [factor, testFactor]
  have h4 : ∀ i : Fin 3, i ≠ 0 → ∫ y : ℝ, factor i y = L * autoBump B (v i / L) := fun i hi => by
    rw [← integral_space_factor B hL]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [factor, testFactor, hi]
  rw [h3, h4 1 (by decide), h4 2 (by decide)]

end Bump

/-! ### The gap bound for the marginal -/

section Marginal

variable {t m : ℝ} {Γ : Measure Space} (B : ContDiffBump (0 : ℝ))

/-- The gap bound for the product test. -/
theorem integral_product_shift_le (hΓ : IsCovarianceMeasure (magneticLimit t) Γ)
    (hmom : MomentConvergence) (heuc : EuclideanInvariance) (hgap : HasMassGap (magneticLimit t) m)
    {c L u : ℝ} (hL : 0 < L) (hc : B.rOut < c) (hu : 0 ≤ u) :
    ∫ v : Space, autoBump B (v 0 - u - 2 * c) * (autoBump B (v 1 / L) * autoBump B (v 2 / L)) ∂Γ
      ≤ Real.exp (-(m * u)) * ∫ v : Space, autoBump B (v 0 - 2 * c)
        * (autoBump B (v 1 / L) * autoBump B (v 2 / L)) ∂Γ := by
  have h := limitCov_shift_le_self hmom heuc hgap (hasCompactSupport_productProfile B c hL)
    (f := productTest B c hL) (tsupport_productTest B hL hc) hu
  have hzero : pullTest (timeShift 0) (productTest B c hL) = productTest B c hL := by
    ext x
    rw [pullTest_apply, shift_zero]
  have key : ∀ s : ℝ, limitCov t (pullTest timeReflection (productTest B c hL))
      (pullTest (timeShift s) (productTest B c hL)) = L ^ 2 * ∫ v : Space,
        autoBump B (v 0 - s - 2 * c) * (autoBump B (v 1 / L) * autoBump B (v 2 / L)) ∂Γ :=
    fun s => by
      rw [limitCov_eq_integral hmom hΓ, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      change ∫ u : Space, pullTest timeReflection (productTest B c hL) u
        * pullTest (timeShift s) (productTest B c hL) (u + v) = _
      rw [integral_productTest]
      ring
  have h0 := key 0
  rw [hzero] at h0
  rw [key u, h0] at h
  simp only [sub_zero] at h
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < L ^ 2)
  linarith

/-- **The gap bound for the first marginal**, tested with a bump. -/
theorem integral_autoBump_shift_le (hΓ : IsCovarianceMeasure (magneticLimit t) Γ)
    (hmom : MomentConvergence) (heuc : EuclideanInvariance) (hgap : HasMassGap (magneticLimit t) m)
    {c u : ℝ} (hc : B.rOut < c) (hu : 0 ≤ u) :
    ∫ v : Space, autoBump B (v 0 - u - 2 * c) ∂Γ
      ≤ Real.exp (-(m * u)) * ∫ v : Space, autoBump B (v 0 - 2 * c) ∂Γ := by
  have := hΓ.finite
  set J : ℝ := ∫ y : ℝ, B y with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun _ => B.nonneg
  have hcont := continuous_autoBump B
  have hcoord := continuous_coord
  have habs : ∀ x, |autoBump B x| ≤ J := fun x => by
    rw [abs_of_nonneg (autoBump_nonneg B x)]
    exact autoBump_le B x
  have hlim : ∀ s : ℝ, Tendsto (fun n : ℕ => ∫ v : Space, autoBump B (v 0 - s - 2 * c)
      * (autoBump B (v 1 / ((n : ℝ) + 1)) * autoBump B (v 2 / ((n : ℝ) + 1))) ∂Γ) atTop
      (𝓝 (∫ v : Space, autoBump B (v 0 - s - 2 * c) * (autoBump B 0 * autoBump B 0) ∂Γ)) :=
    fun s => by
      refine tendsto_integral_of_dominated_convergence (fun _ => J * (J * J)) (fun n => ?_)
        (integrable_const _) (fun n => Eventually.of_forall fun v => ?_)
        (Eventually.of_forall fun v => ?_)
      · exact ((hcont.comp (((hcoord 0).sub continuous_const).sub continuous_const)).mul
          ((hcont.comp ((hcoord 1).div_const _)).mul
            (hcont.comp ((hcoord 2).div_const _)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (habs _) (mul_le_mul (habs _) (habs _) (abs_nonneg _) hJ0)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hJ0
      · have h1 : ∀ i : Fin 3, Tendsto (fun n : ℕ => autoBump B (v i / ((n : ℝ) + 1))) atTop
            (𝓝 (autoBump B 0)) := fun i =>
          (hcont.tendsto 0).comp (tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
        exact tendsto_const_nhds.mul ((h1 1).mul (h1 2))
  have h0 := hlim 0
  simp only [sub_zero] at h0
  have h := le_of_tendsto_of_tendsto' (hlim u) (h0.const_mul (Real.exp (-(m * u)))) fun n =>
    integral_product_shift_le B hΓ hmom heuc hgap (by positivity) hc hu
  rw [integral_mul_const, integral_mul_const] at h
  have hpos := autoBump_zero_pos B
  refine le_of_mul_le_mul_right ?_ (mul_pos hpos hpos)
  linarith

/-! ### Tails -/

/-- The tail bound up to the width of the bump. -/
theorem timeTail_le_of_bump (hΓ : IsCovarianceMeasure (magneticLimit t) Γ)
    (hmom : MomentConvergence) (heuc : EuclideanInvariance) (hgap : HasMassGap (magneticLimit t) m)
    {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    timeTail Γ (s + u + 4 * B.rOut) ≤ Real.exp (-(m * u)) * timeTail Γ s := by
  have := hΓ.finite
  have hr := B.rOut_pos
  have hcont := continuous_autoBump B
  have hcoord := continuous_coord 0
  obtain ⟨hmass0, hmass1⟩ := autoMass_ne_zero_top B
  set E : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(m * u))) with hE
  let φ : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (autoBump B x)
  have hφ : Measurable φ := (ENNReal.continuous_ofReal.comp hcont).measurable
  have hφ0 : ∀ x, 2 * B.rOut ≤ |x| → φ x = 0 := fun x hx => by
    change ENNReal.ofReal (autoBump B x) = 0
    rw [autoBump_eq_zero B hx, ENNReal.ofReal_zero]
  have hmeas : ∀ w : ℝ, Measurable fun p : ℝ × Space => φ (p.2 0 - w - p.1) := fun w =>
    hφ.comp (((hcoord.comp continuous_snd).sub continuous_const).sub continuous_fst).measurable
  have htail : ∀ a : ℝ, MeasurableSet {v : Space | a < v 0} := fun a =>
    (isOpen_lt continuous_const hcoord).measurableSet
  -- the bound for one position of the bump
  have hreal : ∀ w : ℝ, ∫⁻ v : Space, φ (v 0 - w) ∂Γ
      = ENNReal.ofReal (∫ v : Space, autoBump B (v 0 - w) ∂Γ) := fun w =>
    (ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound
      (hcont.comp (hcoord.sub continuous_const)).aestronglyMeasurable (∫ y : ℝ, B y)
      (Eventually.of_forall fun v => by
        change ‖autoBump B (v 0 - w)‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (autoBump_nonneg B _)]
        exact autoBump_le B _)) (Eventually.of_forall fun v => autoBump_nonneg B _)).symm
  have hone : ∀ a : ℝ, 2 * B.rOut < a →
      ∫⁻ v : Space, φ (v 0 - u - a) ∂Γ ≤ E * ∫⁻ v : Space, φ (v 0 - 0 - a) ∂Γ := fun a ha => by
    have h := integral_autoBump_shift_le B hΓ hmom heuc hgap (c := a / 2) (by linarith) hu
    rw [mul_div_cancel₀ a two_ne_zero] at h
    have h1 := hreal (u + a)
    have h2 := hreal a
    simp only [← sub_sub] at h1
    simp only [sub_zero]
    rw [h1, h2, hE, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal h
  -- the integral over the position
  set a₀ : ℝ := s + 2 * B.rOut with ha₀
  have hswap : ∀ w : ℝ, ∫⁻ a in Ioi a₀, ∫⁻ v : Space, φ (v 0 - w - a) ∂Γ
      = ∫⁻ v : Space, (∫⁻ a in Ioi a₀, φ (v 0 - w - a)) ∂Γ := fun w =>
    lintegral_lintegral_swap (hmeas w).aemeasurable
  have hall : ∫⁻ v : Space, (∫⁻ a in Ioi a₀, φ (v 0 - u - a)) ∂Γ
      ≤ E * ∫⁻ v : Space, (∫⁻ a in Ioi a₀, φ (v 0 - 0 - a)) ∂Γ := by
    rw [← hswap, ← hswap, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Ioi fun a ha => hone a (by
      have : a₀ < a := ha
      linarith)
  have hfull : ∀ x : ℝ, ∫⁻ a : ℝ, φ (x - a) = autoMass B := fun x =>
    lintegral_sub_left_eq_self φ x
  -- from below
  have hlow : autoMass B * Γ {v : Space | s + u + 4 * B.rOut < v 0}
      ≤ ∫⁻ v : Space, (∫⁻ a in Ioi a₀, φ (v 0 - u - a)) ∂Γ := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' (htail _) fun v hv => ?_).trans (setLIntegral_le_lintegral _ _)
    have hv' : s + u + 4 * B.rOut < v 0 := hv
    rw [← hfull (v 0 - u), ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_mono fun a => ?_
    by_cases ha : a ∈ Ioi a₀
    · rw [indicator_of_mem ha]
    · have ha' : a ≤ a₀ := not_lt.mp ha
      have h1 : φ (v 0 - u - a) = 0 := hφ0 _ (le_trans (by linarith) (le_abs_self _))
      change φ (v 0 - u - a) ≤ _
      rw [h1]
      exact bot_le
  -- from above
  have hupp : ∫⁻ v : Space, (∫⁻ a in Ioi a₀, φ (v 0 - 0 - a)) ∂Γ
      ≤ autoMass B * Γ {v : Space | s < v 0} := by
    rw [← setLIntegral_const, ← lintegral_indicator (htail s)]
    refine lintegral_mono fun v => ?_
    by_cases hv : v ∈ {v : Space | s < v 0}
    · rw [indicator_of_mem hv, ← hfull (v 0 - 0)]
      exact setLIntegral_le_lintegral _ _
    · rw [indicator_of_notMem hv]
      have hv' : v 0 ≤ s := not_lt.mp hv
      refine (setLIntegral_eq_zero measurableSet_Ioi fun a ha => ?_).le
      have ha' : a₀ < a := ha
      exact hφ0 _ (le_trans (by linarith) (neg_le_abs _))
  have hfinal : Γ {v : Space | s + u + 4 * B.rOut < v 0} ≤ E * Γ {v : Space | s < v 0} := by
    have h1 := hlow.trans (hall.trans (mul_le_mul_right hupp E))
    rw [mul_left_comm] at h1
    exact (ENNReal.mul_le_mul_iff_right hmass0 hmass1).mp h1
  rw [timeTail, timeTail, measureReal_def, measureReal_def,
    ← ENNReal.toReal_ofReal (Real.exp_pos (-(m * u))).le, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hfinal

/-- The tail is continuous from the right. -/
theorem tendsto_timeTail_right (Γ : Measure Space) [IsFiniteMeasure Γ] (s : ℝ) :
    Tendsto (fun n : ℕ => timeTail Γ (s + 1 / ((n : ℝ) + 1))) atTop (𝓝 (timeTail Γ s)) := by
  have hunion : {v : Space | s < v 0} = ⋃ n : ℕ, {v : Space | s + 1 / ((n : ℝ) + 1) < v 0} := by
    ext v
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hv
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hv)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hmono : Monotone fun n : ℕ => {v : Space | s + 1 / ((n : ℝ) + 1) < v 0} := by
    intro n k hnk v hv
    have hv' : s + 1 / ((n : ℝ) + 1) < v 0 := hv
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := Nat.one_div_le_one_div hnk
    change s + 1 / ((k : ℝ) + 1) < v 0
    linarith
  have h := tendsto_measure_iUnion_atTop (μ := Γ) hmono
  rw [← hunion] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

/-- **The tails of the first marginal decay at the rate of the gap.** -/
theorem timeTail_le (hΓ : IsCovarianceMeasure (magneticLimit t) Γ)
    (hmom : MomentConvergence) (heuc : EuclideanInvariance) (hgap : HasMassGap (magneticLimit t) m)
    {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    timeTail Γ (s + u) ≤ Real.exp (-(m * u)) * timeTail Γ s := by
  have := hΓ.finite
  refine le_of_tendsto' (tendsto_timeTail_right Γ (s + u)) fun n => ?_
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  let bump : ContDiffBump (0 : ℝ) :=
    ⟨1 / ((n : ℝ) + 1) / 8, 1 / ((n : ℝ) + 1) / 4, by positivity, by linarith⟩
  have h := timeTail_le_of_bump bump hΓ hmom heuc hgap hs hu
  have h1 : 4 * bump.rOut = 1 / ((n : ℝ) + 1) := by
    change 4 * (1 / ((n : ℝ) + 1) / 4) = _
    ring
  rwa [h1] at h

end Marginal

end IsingMag

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Definitions
public import IsingMag.Lattice.DiscreteLaws
public import IsingMag.Lattice.LimitCovariance
public import IsingMag.Lattice.Overlap
public import IsingMag.Lattice.PairBounds
public import IsingMag.Lattice.SpinSumCovariance
public import IsingMag.Lattice.Susceptibility

/-!
# The translation-reduced covariance measure of the limit field

At the field `1 / s_R` the covariances `K(x)` give the points `x / R` the masses `(R³ / s_R²) K(x)`.
Normalized, these are laws on `ℝ³` with bounded fourth moments.

* `exists_scaled_laws`: these laws, their integrals and the bound of the fourth moments.
* `tendsto_covar_sub_overlap`: the covariance of two smears is up to `o(1)` the total mass times the
  integral of the overlap of the tests.
* `covariance_measure`: there is exactly one covariance measure of `Φ_1`.  Its mass is the limit of
  the total masses, its second moment is positive, and the normalized second moments converge.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-- The covariance `K(x)` at the field `1 / s_R`. -/
noncomputable def unitCov (R : ℝ) (x : Site) : ℝ :=
  pairCov criticalCoupling (1 / criticalScale R) x

/-- The sum of the covariances at the field `1 / s_R`. -/
noncomputable def unitSum (R : ℝ) : ℝ := ∑' x, unitCov R x

theorem norm_scaled_le {R : ℝ} (hR : 0 < R) (x : Site) : ‖scaled R x‖ ≤ 2 * (‖x‖ / R) := by
  have h1 : ∀ i, (x i : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := fun i => by
    have h2 := norm_le_pi_norm x i
    rw [Int.norm_eq_abs] at h2
    rw [← sq_abs (x i : ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
  rw [norm_scaled_sq, mul_pow, div_pow, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h3 : ∑ i, (x i : ℝ) ^ 2 ≤ ∑ _i : Fin 3, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => h1 i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  push_cast at h3
  nlinarith [sq_nonneg ‖x‖]

section Critical

variable {Δ : ℝ} (hin : CriticalInputs Δ)

include hin

theorem unitCov_nonneg (R : ℝ) (x : Site) : 0 ≤ unitCov R x :=
  pairCov_nonneg criticalCoupling_nonneg (critical_plusMean hin) _ x

theorem summable_unitCov {R : ℝ} (hR : 1 ≤ R) : Summable (unitCov R) :=
  summable_pairCov criticalCoupling_nonneg (critical_plusMean hin)
    (one_div_pos.mpr (blockScale_pos criticalCoupling_nonneg hR))

/-- The bound of a covariance with the fourth power of the distance. -/
theorem exists_unitCov_fourth_le (hbounds : PairBounds) : ∃ a C R₀ : ℝ, 0 < a ∧ 0 < C ∧ 1 ≤ R₀ ∧
    ∀ R : ℝ, R₀ ≤ R → ∀ x : Site, unitCov R x * ‖scaled R x‖ ^ 4
      ≤ 16 * unitCov R x + C * realAverage criticalCorr R
        * (‖scaled R x‖ ^ 4 * Real.exp (-(a * ‖scaled R x‖))) := by
  obtain ⟨c, C, R₀, hc, hC, hb⟩ := hbounds 1 1 one_pos le_rfl
  refine ⟨c / 2, C, max 1 R₀, by positivity, hC, le_max_left _ _, fun R hR x => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hK := unitCov_nonneg hin R x
  have hA : 0 < realAverage criticalCorr R := ravg_pos criticalCoupling_nonneg hR1
  set r : ℝ := ‖scaled R x‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hrx : r ≤ 2 * (‖x‖ / R) := norm_scaled_le hR0 x
  rcases le_or_gt r 2 with h2 | h2
  · have h3 : r ^ 4 ≤ 16 := by
      calc r ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ hr0 h2 4
        _ = 16 := by norm_num
    have h4 : unitCov R x * r ^ 4 ≤ 16 * unitCov R x := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h3 hK
    have h5 : 0 ≤ C * realAverage criticalCorr R * (r ^ 4 * Real.exp (-(c / 2 * r))) := by
      positivity
    linarith
  · have hfar : R ≤ ‖x‖ := by
      have h3 : 1 < ‖x‖ / R := by linarith
      exact ((one_lt_div hR0).mp h3).le
    have h3 := (hb 1 R (by simp) (by simp) ((le_max_right _ _).trans hR) x).2
    rw [max_eq_right (hR1.trans hfar), min_eq_right hfar] at h3
    have h4 : Real.exp (-(c * ‖x‖ / R)) ≤ Real.exp (-(c / 2 * r)) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      calc c / 2 * r ≤ c / 2 * (2 * (‖x‖ / R)) := mul_le_mul_of_nonneg_left hrx (by positivity)
        _ = c * ‖x‖ / R := by ring
    have h5 : unitCov R x ≤ C * realAverage criticalCorr R * Real.exp (-(c / 2 * r)) :=
      h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    have h6 := mul_le_mul_of_nonneg_right h5 (pow_nonneg hr0 4)
    calc unitCov R x * r ^ 4
        ≤ C * realAverage criticalCorr R * Real.exp (-(c / 2 * r)) * r ^ 4 := h6
      _ = C * realAverage criticalCorr R * (r ^ 4 * Real.exp (-(c / 2 * r))) := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The fourth moments are bounded in terms of the total mass. -/
theorem exists_fourth_moment_le (hbounds : PairBounds) {κ : ℝ} (hκ : 0 < κ)
    (hmass : ∀ᶠ R : ℝ in atTop, κ ≤ R ^ 3 / criticalScale R ^ 2 * unitSum R) :
    ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, Summable (fun x => unitCov R x * ‖scaled R x‖ ^ 4) ∧
      ∑' x, unitCov R x * ‖scaled R x‖ ^ 4 ≤ C * unitSum R := by
  have hβ := criticalCoupling_nonneg
  obtain ⟨a, C, R₀, ha, hC, hR₀, hb⟩ := exists_unitCov_fourth_le hin hbounds
  obtain ⟨ε, K, hA⟩ := exists_avgBounds hβ hin.pair hin.ratio
  obtain ⟨c₂, hc₂, hscale⟩ := hA.exists_le_blockScale_sq hβ
  have htest := test_pow_mul_exp ha
  set I : ℝ := ∫ v : Space, ‖v‖ ^ 4 * Real.exp (-(a * ‖v‖)) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun v => by positivity
  refine ⟨16 + C * (I + 1) / (c₂ * κ), ?_⟩
  filter_upwards [eventually_ge_atTop R₀, hmass,
    (tendsto_riemann htest).eventually_lt_const (lt_add_one I)] with R hR hm hri
  have hR1 : 1 ≤ R := hR₀.trans hR
  have hR0 : 0 < R := by linarith
  have hs : 0 < criticalScale R := blockScale_pos hβ hR1
  have hA0 : 0 < realAverage criticalCorr R := ravg_pos hβ hR1
  have hS0 : 0 ≤ unitSum R := tsum_nonneg (unitCov_nonneg hin R)
  have hsum1 := (summable_unitCov hin hR1).mul_left 16
  have hsum2 := (hasSum_scaled htest hR1).summable.mul_left (C * realAverage criticalCorr R)
  have hsum : Summable fun x => unitCov R x * ‖scaled R x‖ ^ 4 :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (unitCov_nonneg hin R x) (by positivity))
      (hb R hR) (hsum1.add hsum2)
  refine ⟨hsum, (hsum.tsum_le_tsum (hb R hR) (hsum1.add hsum2)).trans ?_⟩
  rw [hsum1.tsum_add hsum2, tsum_mul_left, tsum_mul_left, add_mul]
  refine add_le_add le_rfl ?_
  rw [div_lt_iff₀ (by positivity)] at hri
  -- the average at the scale `R` against the total mass
  have h1 : c₂ * κ * (realAverage criticalCorr R * R ^ 3) ≤ unitSum R := by
    have h2 : c₂ * (R ^ 6 * realAverage criticalCorr R) ≤ criticalScale R ^ 2 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ravg_le_avg hβ hR1) (by positivity))
        hc₂.le).trans (hscale R hR1)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hm
    have h3 : κ * (c₂ * (R ^ 6 * realAverage criticalCorr R)) ≤ R ^ 3 * unitSum R :=
      (mul_le_mul_of_nonneg_left h2 hκ.le).trans hm
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h3) (by positivity : 0 < R ^ 3)
    ring
  calc C * realAverage criticalCorr R
        * ∑' x : Site, ‖scaled R x‖ ^ 4 * Real.exp (-(a * ‖scaled R x‖))
      ≤ C * realAverage criticalCorr R * ((I + 1) * R ^ 3) :=
        mul_le_mul_of_nonneg_left hri.le (by positivity)
    _ = C * (I + 1) / (c₂ * κ) * (c₂ * κ * (realAverage criticalCorr R * R ^ 3)) := by
        field_simp
    _ ≤ C * (I + 1) / (c₂ * κ) * unitSum R := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The laws of the points `x / R` with masses proportional to the covariances `K(x)`. -/
theorem exists_scaled_laws (hbounds : PairBounds) {κ : ℝ} (hκ : 0 < κ)
    (hmass : ∀ᶠ R : ℝ in atTop, κ ≤ R ^ 3 / criticalScale R ^ 2 * unitSum R) :
    ∃ (P : ℝ → ProbabilityMeasure Space) (C : ℝ), ∀ᶠ R : ℝ in atTop,
      (∀ F : Space → ℝ, Summable (fun x => unitCov R x * |F (scaled R x)|) →
        Integrable F (P R : Measure Space) ∧
          ∑' x, unitCov R x * F (scaled R x) = unitSum R * ∫ v, F v ∂(P R : Measure Space)) ∧
      (Integrable (fun v : Space => (‖v‖ ^ 2) ^ 2) (P R : Measure Space) ∧
        ∫ v : Space, (‖v‖ ^ 2) ^ 2 ∂(P R : Measure Space) ≤ C) ∧
      Summable fun x => unitCov R x * ‖scaled R x‖ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_fourth_moment_le hin hbounds hκ hmass
  have hex : ∀ R : ℝ, ∃ P : ProbabilityMeasure Space, 1 ≤ R → 0 < unitSum R →
      ∀ F : Space → ℝ, Summable (fun x => unitCov R x * |F (scaled R x)|) →
        Integrable F (P : Measure Space) ∧
          ∑' x, unitCov R x * F (scaled R x) = unitSum R * ∫ v, F v ∂(P : Measure Space) := by
    intro R
    by_cases h : 1 ≤ R ∧ 0 < unitSum R
    · obtain ⟨hR, hS⟩ := h
      have hsum := summable_unitCov hin hR
      have h1 : HasSum (fun x => unitCov R x / unitSum R) 1 := by
        have h2 := hsum.hasSum.div_const (unitSum R)
        rwa [← unitSum, div_self hS.ne'] at h2
      obtain ⟨P, hP⟩ := exists_discrete_law
        (fun x => div_nonneg (unitCov_nonneg hin R x) hS.le) h1 (scaled R)
      refine ⟨P, fun _ _ F hF => ?_⟩
      obtain ⟨h3, h4⟩ := hP F ((hF.div_const (unitSum R)).congr fun x => by ring)
      refine ⟨h3, ?_⟩
      rw [h4, ← tsum_mul_left]
      exact tsum_congr fun x => by field_simp
    · exact ⟨⟨Measure.dirac 0, inferInstance⟩, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose P hP using hex
  refine ⟨P, C, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hmass, hC] with R hR hm hR4
  have hs : 0 < criticalScale R := blockScale_pos criticalCoupling_nonneg hR
  have hS : 0 < unitSum R := by
    have h1 : 0 < R ^ 3 / criticalScale R ^ 2 := by positivity
    exact pos_of_mul_pos_right (hκ.trans_le hm) h1.le
  have hfour : ∀ v : Space, (‖v‖ ^ 2) ^ 2 = ‖v‖ ^ 4 := fun v => by ring
  have h1 := hP R hR hS (fun v => (‖v‖ ^ 2) ^ 2) (hR4.1.congr fun x => by
    rw [abs_of_nonneg (by positivity), hfour])
  refine ⟨hP R hR hS, ⟨h1.1, ?_⟩, ?_⟩
  · have h2 := h1.2
    simp only [hfour] at h2 ⊢
    have h3 := hR4.2
    rw [h2, mul_comm C] at h3
    exact le_of_mul_le_mul_left h3 hS
  · have hK := unitCov_nonneg hin R
    refine Summable.of_nonneg_of_le (fun x => mul_nonneg (hK x) (by positivity)) (fun x => ?_)
      ((summable_unitCov hin hR).add hR4.1)
    have h2 : ‖scaled R x‖ ^ 2 ≤ 1 + ‖scaled R x‖ ^ 4 := by
      nlinarith [sq_nonneg (‖scaled R x‖ ^ 2 - 1), sq_nonneg (‖scaled R x‖ ^ 2)]
    calc unitCov R x * ‖scaled R x‖ ^ 2 ≤ unitCov R x * (1 + ‖scaled R x‖ ^ 4) :=
          mul_le_mul_of_nonneg_left h2 (hK x)
      _ = _ := by ring

/-- The covariance of two smears is asymptotically an integral of the overlap. -/
theorem tendsto_covar_sub_overlap {m : ℝ}
    (hmass : Tendsto (fun R : ℝ => R ^ 3 / criticalScale R ^ 2 * unitSum R) atTop (𝓝 m))
    {P : ℝ → ProbabilityMeasure Space} (hP : ∀ᶠ R : ℝ in atTop,
      ∀ F : Space → ℝ, Summable (fun x => unitCov R x * |F (scaled R x)|) →
        Integrable F (P R : Measure Space) ∧
          ∑' x, unitCov R x * F (scaled R x) = unitSum R * ∫ v, F v ∂(P R : Measure Space))
    (f g : 𝓢(Space, ℝ)) :
    Tendsto (fun R : ℝ => covar criticalCoupling (constField (1 / criticalScale R))
        (fun σ => blockField (criticalScale R) R σ f) (fun σ => blockField (criticalScale R) R σ g)
      - R ^ 3 / criticalScale R ^ 2 * unitSum R * ∫ v, overlap f g v ∂(P R : Measure Space)) atTop
      (𝓝 0) := by
  obtain ⟨G, hG0, hG⟩ := exists_schwartz_bound g
  set D : ℝ := G * ∫ u, |f u| with hD
  have hbound : ∀ v, |overlap f g v| ≤ D := abs_overlap_le f g hG
  have hm1 : 0 < |m| + 1 := by positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hη : 0 < ε / (2 * (|m| + 1)) := by positivity
  filter_upwards [eventually_ge_atTop 1, hP, tendsto_lattice_overlap f g hη,
    hmass.eventually_lt_const ((le_abs_self m).trans_lt (lt_add_one |m|))] with R hR hPR hov hmR
  have hs : 0 < criticalScale R := blockScale_pos criticalCoupling_nonneg hR
  have hK := unitCov_nonneg hin R
  have hsum := summable_unitCov hin hR
  have hq : 0 < R ^ 3 / criticalScale R ^ 2 := by positivity
  have hS0 : 0 ≤ unitSum R := tsum_nonneg hK
  have hsum1 : Summable fun x => unitCov R x * overlap f g (scaled R x) :=
    Summable.of_norm_bounded (hsum.mul_right D) fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK x)]
      exact mul_le_mul_of_nonneg_left (hbound _) (hK x)
  have hsum1' : Summable fun x => unitCov R x * |overlap f g (scaled R x)| :=
    hsum1.abs.congr fun x => by rw [abs_mul, abs_of_nonneg (hK x)]
  have hdiff : ∀ x, ‖unitCov R x * (latticeOverlap R f g (scaled R x) - overlap f g (scaled R x))‖
      ≤ unitCov R x * (ε / (2 * (|m| + 1))) := fun x => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK x)]
    exact mul_le_mul_of_nonneg_left (hov _) (hK x)
  have hsum2 : Summable fun x =>
      unitCov R x * (latticeOverlap R f g (scaled R x) - overlap f g (scaled R x)) :=
    Summable.of_norm_bounded (hsum.mul_right _) hdiff
  have h1 := covar_blockField (critical_plusMean hin) (1 / criticalScale R) hR f g
  have h2 : ∑' w, pairCov criticalCoupling (1 / criticalScale R) w
        * latticeOverlap R f g (scaled R w)
      = (∑' x, unitCov R x * (latticeOverlap R f g (scaled R x) - overlap f g (scaled R x)))
        + unitSum R * ∫ v, overlap f g v ∂(P R : Measure Space) := by
    rw [← (hPR _ hsum1').2, ← hsum2.tsum_add hsum1]
    exact tsum_congr fun x => by rw [unitCov]; ring
  have h3 : |∑' x, unitCov R x * (latticeOverlap R f g (scaled R x) - overlap f g (scaled R x))|
      ≤ unitSum R * (ε / (2 * (|m| + 1))) := by
    refine tsum_of_norm_bounded ?_ hdiff
    exact hsum.hasSum.mul_right _
  rw [h1, h2, mul_add, ← mul_assoc, add_sub_cancel_right, dist_zero_right, Real.norm_eq_abs,
    abs_mul, abs_of_pos hq]
  calc R ^ 3 / criticalScale R ^ 2 * |∑' x, unitCov R x
          * (latticeOverlap R f g (scaled R x) - overlap f g (scaled R x))|
      ≤ R ^ 3 / criticalScale R ^ 2 * (unitSum R * (ε / (2 * (|m| + 1)))) :=
        mul_le_mul_of_nonneg_left h3 hq.le
    _ = R ^ 3 / criticalScale R ^ 2 * unitSum R * (ε / (2 * (|m| + 1))) := by ring
    _ ≤ (|m| + 1) * (ε / (2 * (|m| + 1))) := mul_le_mul_of_nonneg_right hmR.le hη.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

end Critical

/-- The covariance under the limit law. -/
theorem covariance_eq_limitCov (hmom : MomentConvergence) (t : ℝ) (f g : 𝓢(Space, ℝ)) :
    ProbabilityTheory.covariance (fun ω : TemperedField => ω f) (fun ω => ω g)
      (magneticLimit t : Measure TemperedField) = limitCov t f g := by
  have h2 : ∀ k : 𝓢(Space, ℝ), MemLp (fun ω : TemperedField => ω k) 2
      (magneticLimit t : Measure TemperedField) := fun k =>
    (memLp_two_iff_integrable_sq (continuous_eval k).aestronglyMeasurable).mpr
      ((integrable_smear_mul hmom t k k).congr (Eventually.of_forall fun ω => (sq (ω k)).symm))
  exact ProbabilityTheory.covariance_eq_sub (h2 f) (h2 g)

/-- Two smears with disjoint supports and a positive covariance. -/
theorem exists_disjoint_smears {Δ : ℝ} (hin : CriticalInputs Δ) (hmom : MomentConvergence)
    (hbounds : PairBounds) : ∃ f g : 𝓢(Space, ℝ), overlap f g 0 = 0 ∧ 0 < limitCov 1 f g := by
  let v : Space := EuclideanSpace.single 0 4
  have hv : ‖v‖ = 4 := by
    change ‖EuclideanSpace.single (0 : Fin 3) (4 : ℝ)‖ = 4
    rw [norm_time, abs_of_pos four_pos]
  let g : 𝓢(Space, ℝ) := pullTest (translation v) radialTest
  have hg : ∀ x, g x = radialTest (x - v) := fun x => by
    change radialTest (translation v x) = _
    rw [translation_apply]
  have hgs : HasCompactSupport g := hasCompactSupport_pullTest _ hasCompactSupport_radialTest
  have hg0 : ∀ x, 0 ≤ g x := fun x => by rw [hg]; exact radialTest_nonneg _
  have hpos : ∀ {k : 𝓢(Space, ℝ)} (x : Space), HasCompactSupport k → (∀ x, 0 ≤ k x) → k x = 1 →
      0 < ∫ x, k x := fun {k} x hk hk0 hx =>
    k.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hk hk0 (x := x)
      (by rw [hx]; exact one_ne_zero)
  have hf1 : radialTest 0 = 1 := radialTest_eq_one (by rw [norm_zero]; exact zero_le_one)
  have hg1 : g v = 1 := by rw [hg, sub_self, hf1]
  refine ⟨radialTest, g, ?_, ?_⟩
  · refine integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)
    change radialTest u * g (u + 0) = 0
    rw [add_zero, hg]
    rcases le_or_gt 2 ‖u‖ with hu | hu
    · rw [radialTest_apply, radialProfile_eq_zero hu, zero_mul]
    · have h1 : 2 ≤ ‖u - v‖ := by
        have h2 := norm_sub_norm_le v u
        rw [norm_sub_rev, hv] at h2
        linarith
      rw [radialTest_apply (u - v), radialProfile_eq_zero h1, mul_zero]
  · obtain ⟨κ, hκ, hlow⟩ := exists_smear_cov_lower hin hbounds hasCompactSupport_radialTest hgs
      radialTest_nonneg hg0 (hpos 0 hasCompactSupport_radialTest radialTest_nonneg hf1)
      (hpos v hgs hg0 hg1)
    exact hκ.trans_le (ge_of_tendsto (tendsto_covar_smear hmom 1 radialTest g) hlow)

/-- **The covariance measure of the limit field.** -/
theorem covariance_measure {Δ : ℝ} (hin : CriticalInputs Δ) (hmom : MomentConvergence)
    (hbounds : PairBounds) {m : ℝ} (hm : 0 < m)
    (hmass : Tendsto (fun R : ℝ => R ^ 3 / criticalScale R ^ 2 * unitSum R) atTop (𝓝 m)) :
    ∃ Γ : Measure Space, IsCovarianceMeasure (magneticLimit 1) Γ ∧
      (∀ Γ' : Measure Space, IsCovarianceMeasure (magneticLimit 1) Γ' → Γ' = Γ) ∧
      Γ.real univ = m ∧ Integrable (fun v : Space => ‖v‖ ^ 2) Γ ∧ 0 < ∫ v : Space, ‖v‖ ^ 2 ∂Γ ∧
      Tendsto (fun R : ℝ => (∑' x, ‖scaled R x‖ ^ 2 * unitCov R x) / unitSum R) atTop
        (𝓝 ((∫ v : Space, ‖v‖ ^ 2 ∂Γ) / m)) := by
  obtain ⟨P, C, hP⟩ := exists_scaled_laws hin hbounds (half_pos hm)
    ((hmass.eventually_const_lt (half_lt_self hm)).mono fun R hR => hR.le)
  have hfour : ∀ v : Space, (‖v‖ ^ 2) ^ 2 = ‖v‖ ^ 4 := fun v => by ring
  have hbdd : ∀ (Λ : Measure Space) [IsFiniteMeasure Λ] (f g : 𝓢(Space, ℝ)),
      Integrable (overlap f g) Λ := fun Λ _ f g => by
    obtain ⟨G, -, hG⟩ := exists_schwartz_bound g
    exact Integrable.of_bound (continuous_overlap f g).aestronglyMeasurable _
      (Eventually.of_forall (abs_overlap_le f g hG))
  -- limits along ultrafilters
  have hlim : ∀ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ atTop →
      ∃ Q : ProbabilityMeasure Space, Tendsto P U (𝓝 Q) := fun U hU =>
    exists_ultrafilter_limit (C := C) U ((hP.filter_mono hU).mono fun R hR => by
      simp only [← hfour]
      exact hR.2.1)
  have hident : ∀ (U : Ultrafilter ℝ) (Q : ProbabilityMeasure Space), (U : Filter ℝ) ≤ atTop →
      Tendsto P U (𝓝 Q) → ∀ f g : 𝓢(Space, ℝ),
        limitCov 1 f g = m * ∫ v, overlap f g v ∂(Q : Measure Space) := fun U Q hU hQ f g => by
    obtain ⟨G, -, hG⟩ := exists_schwartz_bound g
    have h1 := (tendsto_covar_smear hmom 1 f g).mono_left hU
    have h2 := (tendsto_covar_sub_overlap hin hmass (hP.mono fun R hR => hR.1) f g).mono_left hU
    have h3 := (hmass.mono_left hU).mul
      (tendsto_integral_of_bounded hQ (continuous_overlap f g) (abs_overlap_le f g hG))
    have h4 := h2.add h3
    simp only [sub_add_cancel, zero_add] at h4
    exact tendsto_nhds_unique h1 h4
  obtain ⟨Q, hQ⟩ := hlim (Ultrafilter.of atTop) (Ultrafilter.of_le _)
  have hQcov := hident _ Q (Ultrafilter.of_le _) hQ
  have hsecond : ∀ (U : Ultrafilter ℝ) (Q : ProbabilityMeasure Space), (U : Filter ℝ) ≤ atTop →
      Tendsto P U (𝓝 Q) → Integrable (fun v : Space => ‖v‖ ^ 2) (Q : Measure Space) ∧
        Tendsto (fun R => ∫ v : Space, ‖v‖ ^ 2 ∂(P R : Measure Space)) U
          (𝓝 (∫ v : Space, ‖v‖ ^ 2 ∂(Q : Measure Space))) := fun U Q hU hQ =>
    integrable_and_tendsto_of_sq_le hQ (F := fun v : Space => ‖v‖ ^ 2) (by fun_prop) (C := C)
      ((hP.filter_mono hU).mono fun R hR => hR.2.1)
  have hconv : Tendsto (fun R => ∫ v : Space, ‖v‖ ^ 2 ∂(P R : Measure Space)) atTop
      (𝓝 (∫ v : Space, ‖v‖ ^ 2 ∂(Q : Measure Space))) := by
    refine (tendsto_iff_ultrafilter _ _ _).mpr fun U hU => ?_
    obtain ⟨Q', hQ'⟩ := hlim U hU
    have h1 : (Q' : Measure Space) = Q := measure_ext_of_overlap fun f g =>
      mul_left_cancel₀ hm.ne' ((hident U Q' hU hQ' f g).symm.trans (hQcov f g))
    rw [← h1]
    exact (hsecond U Q' hU hQ').2
  -- the measure
  set Γ : Measure Space := ENNReal.ofReal m • (Q : Measure Space) with hΓ
  have hfin : IsFiniteMeasure Γ := (Q : Measure Space).smul_finite ENNReal.ofReal_ne_top
  have hint : ∀ F : Space → ℝ, ∫ v, F v ∂Γ = m * ∫ v, F v ∂(Q : Measure Space) := fun F => by
    rw [hΓ, integral_smul_measure, ENNReal.toReal_ofReal hm.le, smul_eq_mul]
  have hΓcov : ∀ f g : 𝓢(Space, ℝ), limitCov 1 f g = ∫ v, overlap f g v ∂Γ := fun f g => by
    rw [hint]
    exact hQcov f g
  have hint2 := (hsecond _ Q (Ultrafilter.of_le _) hQ).1
  have hint2' : Integrable (fun v : Space => ‖v‖ ^ 2) Γ := hint2.smul_measure ENNReal.ofReal_ne_top
  refine ⟨Γ, ⟨hfin, fun f g => (covariance_eq_limitCov hmom 1 f g).trans (hΓcov f g)⟩,
    fun Γ' hΓ' => ?_, ?_, hint2', ?_, ?_⟩
  · have := hΓ'.finite
    exact measure_ext_of_overlap fun f g => ((hΓ'.covariance f g).symm.trans
      (covariance_eq_limitCov hmom 1 f g)).trans (hΓcov f g)
  · rw [hΓ, measureReal_ennreal_smul_apply, probReal_univ, mul_one, ENNReal.toReal_ofReal hm.le]
  · -- the measure is not concentrated at the origin
    have h0 : 0 ≤ ∫ v : Space, ‖v‖ ^ 2 ∂Γ := integral_nonneg fun v => by positivity
    refine lt_of_le_of_ne h0 fun h1 => ?_
    have h2 := (integral_eq_zero_iff_of_nonneg (fun v : Space => sq_nonneg ‖v‖) hint2').mp h1.symm
    obtain ⟨f, g, hfg, hpos⟩ := exists_disjoint_smears hin hmom hbounds
    refine hpos.ne' ((hΓcov f g).trans ?_)
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h2] with v hv
    have h3 : v = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hv)
    rw [h3, hfg]
    rfl
  · rw [hint, mul_div_cancel_left₀ _ hm.ne']
    refine hconv.congr' ?_
    filter_upwards [hP, hmass.eventually_const_lt hm, eventually_ge_atTop 1] with R hR hmR hR1
    have hS : unitSum R ≠ 0 := fun h => by
      rw [h, mul_zero] at hmR
      exact lt_irrefl _ hmR
    -- the second moment is finite on the lattice
    have hsum2 : Summable fun x => unitCov R x * |‖scaled R x‖ ^ 2| :=
      hR.2.2.congr fun x => by rw [abs_of_nonneg (by positivity)]
    have h1 := (hR.1 (fun v => ‖v‖ ^ 2) hsum2).2
    rw [eq_div_iff hS, mul_comm, ← h1]
    exact tsum_congr fun x => mul_comm _ _

end IsingMag

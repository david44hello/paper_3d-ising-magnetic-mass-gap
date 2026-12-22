-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PairBounds
public import IsingMag.Lattice.RadialTest

/-!
# Covariances of block spins against covariances of smears

Covariances of spins are nonnegative, so a covariance of two linear combinations of spins with
nonnegative coefficients increases with the coefficients.

* `exists_block_le_smear`: the covariance of the block spins of radius `lam R` about `0` and `z` is
  at most a constant times the covariance of a radial smear and its translate by `v`, for all `v` at
  distance at most `1 / 2` from `z / R`.
* `exists_block_far`: this covariance is at most a constant times `exp (-c |z| / R)` when
  `|z| ≥ 2 R`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {β : ℝ}

/-- The block spin of the cube of radius `a` about `z`. -/
noncomputable abbrev cubeSpin (β : ℝ) (z : Site) (a : ℕ) : (Site → Bool) → ℝ :=
  blockSpin (closedCube z a) (avg β a)

/-- The coefficient of the block spins of radius `a`. -/
noncomputable def blockCoef (β : ℝ) (a : ℕ) : ℝ := (((2 * a + 1) ^ 3 : ℕ) * √(avg β a))⁻¹

theorem cubeSpin_eq (β : ℝ) (z : Site) (a : ℕ) :
    cubeSpin β z a = linearSum (closedCube z a) fun _ => blockCoef β a := by
  funext σ
  change (∑ x ∈ closedCube z a, spin (σ x)) / ((closedCube z a).card * √(avg β a)) = _
  rw [linearSum, div_eq_inv_mul, Finset.mul_sum, card_closedCube]
  rfl

theorem blockCoef_nonneg (β : ℝ) (a : ℕ) : 0 ≤ blockCoef β a := by
  unfold blockCoef
  positivity

section Monotone

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- The covariance of linear combinations of spins increases with nonnegative coefficients. -/
theorem covar_linearSum_mono (h : ℝ) {A A' B B' : Finset Site} {d d' e e' : Site → ℝ}
    (hA : A ⊆ A') (hB : B ⊆ B') (he : ∀ x, 0 ≤ e x) (hd' : ∀ x, 0 ≤ d' x)
    (he' : ∀ x, 0 ≤ e' x) (hdd : ∀ x ∈ A, d x ≤ d' x) (hee : ∀ x ∈ B, e x ≤ e' x) :
    covar β (constField h) (linearSum A d) (linearSum B e)
      ≤ covar β (constField h) (linearSum A' d') (linearSum B' e') := by
  have hK : ∀ y : Site, 0 ≤ covar β (constField h) (fun σ => spin (σ 0)) fun σ => spin (σ y) :=
    fun y => covar_nonneg hβ hplus _ (continuous_spin_apply 0) (continuous_spin_apply y)
      (spin_monotone 0) (spin_monotone y)
  rw [covar_linearSum_linearSum hβ hplus, covar_linearSum_linearSum hβ hplus]
  refine (Finset.sum_le_sum fun x hx => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hA fun x _ _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hd' x) (he' y)) (hK _))
  refine (Finset.sum_le_sum fun y hy => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hB fun y _ _ =>
      mul_nonneg (mul_nonneg (hd' x) (he' y)) (hK _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hdd x hx) (hee y hy) (he y) (hd' x)) (hK _)

/-- The covariance of two block spins is at most the largest pair covariance divided by the
average. -/
theorem covar_cubeSpin_le (h : ℝ) {z : Site} {a : ℕ} (ha : 1 ≤ a) {κ : ℝ}
    (hκ : ∀ x ∈ closedCube 0 a, ∀ y ∈ closedCube z a,
      covar β (constField h) (fun σ => spin (σ 0)) (fun σ => spin (σ (y - x))) ≤ κ) :
    covar β (constField h) (cubeSpin β 0 a) (cubeSpin β z a) ≤ κ / avg β a := by
  have hA := avg_pos hβ ha
  have hb := blockCoef_nonneg β a
  rw [cubeSpin_eq, cubeSpin_eq, covar_linearSum_linearSum hβ hplus]
  have hsum : ∑ x ∈ closedCube 0 a, ∑ y ∈ closedCube z a, blockCoef β a * blockCoef β a
      * covar β (constField h) (fun σ => spin (σ 0)) (fun σ => spin (σ (y - x)))
      ≤ (closedCube 0 a).card * ((closedCube z a).card * (blockCoef β a * blockCoef β a * κ)) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun y hy =>
      mul_le_mul_of_nonneg_left (hκ x hx y hy) (mul_nonneg hb hb)
  refine hsum.trans (le_of_eq ?_)
  rw [card_closedCube, card_closedCube, blockCoef]
  have hN : ((((2 * a + 1) ^ 3 : ℕ)) : ℝ) ≠ 0 := by positivity
  have hs : √(avg β a) * √(avg β a) = avg β a := Real.mul_self_sqrt hA.le
  have hs0 : √(avg β a) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hdiv : κ / avg β a = κ / (√(avg β a) * √(avg β a)) := by rw [hs]
  rw [hdiv]
  field_simp

end Monotone

/-! ### Norms of scaled sites -/

theorem scaled_eq_smul (R : ℝ) (z : Site) : scaled R z = R⁻¹ • scaled 1 z := by
  ext i
  simp only [scaled, PiLp.smul_apply, smul_eq_mul]
  rw [div_one, div_eq_inv_mul]

theorem norm_scaled {R : ℝ} (hR : 0 < R) (z : Site) : ‖scaled R z‖ = ‖scaled 1 z‖ / R := by
  rw [scaled_eq_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]

theorem scaled_sub (R : ℝ) (x y : Site) : scaled R (x - y) = scaled R x - scaled R y := by
  ext i
  simp only [scaled, Pi.sub_apply, PiLp.sub_apply]
  push_cast
  ring

theorem norm_scaled_le {R : ℝ} (hR : 0 < R) (z : Site) : ‖scaled R z‖ ≤ 2 * (‖z‖ / R) := by
  refine norm_le_two_mul (div_nonneg (norm_nonneg _) hR.le) fun i => ?_
  have h1 : |(z i : ℝ)| ≤ ‖z‖ := by
    have h := norm_le_pi_norm z i
    rwa [Int.norm_eq_abs] at h
  change |(z i : ℝ) / R| ≤ _
  rw [abs_div, abs_of_pos hR]
  exact div_le_div_of_nonneg_right h1 hR.le

/-! ### Blocks and smears -/

/-- A smear of a compactly supported test as a linear combination of spins. -/
theorem smear_eq_linearSum (s : ℝ) {R : ℝ} (hR : 1 ≤ R) {f : 𝓢(Space, ℝ)}
    (hf : HasCompactSupport f) : (fun σ => blockField s R σ f)
      = linearSum (testSites f R) fun z => s⁻¹ * f (scaled R z) :=
  funext fun σ => blockField_eq_sum s hR σ hf subset_rfl

/-- On the block about `z` the translate by `v` of the test is one. -/
theorem translate_eq_one {lam R : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 4) (hR : 0 < R)
    {z x : Site} {v : Space} (hv : ‖scaled R z - v‖ ≤ 1 / 2) (hx : x ∈ closedCube z ⌊lam * R⌋₊) :
    pullTest (translation v) radialTest (scaled R x) = 1 := by
  rw [pullTest_apply, translation_apply]
  refine radialTest_eq_one ?_
  have h1 : ‖x - z‖ ≤ lam * R := by
    rw [← dist_eq_norm]
    exact (mem_closedCube.mp hx).trans (Nat.floor_le (by positivity))
  have h2 : ‖scaled R x - scaled R z‖ ≤ 1 / 2 := by
    rw [← scaled_sub]
    refine (norm_scaled_le hR _).trans ?_
    have h3 : ‖x - z‖ / R ≤ lam := by rwa [div_le_iff₀ hR]
    linarith
  calc ‖scaled R x - v‖ = ‖(scaled R x - scaled R z) + (scaled R z - v)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖scaled R x - scaled R z‖ + ‖scaled R z - v‖ := norm_add_le _ _
    _ ≤ 1 := by linarith

theorem translation_zero_test : pullTest (translation 0) radialTest = radialTest := by
  ext x
  rw [pullTest_apply, translation_apply, sub_zero]

section Critical

variable {Δ : ℝ} (hin : CriticalInputs Δ)

include hin

/-- The coefficient of the block spins is at most a constant divided by `s_R`. -/
theorem exists_blockCoef_le {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 4) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ R : ℝ, lam⁻¹ ≤ R →
      blockCoef criticalCoupling ⌊lam * R⌋₊ ≤ κ * (criticalScale R)⁻¹ := by
  have hβ := criticalCoupling_nonneg
  obtain ⟨ε, K, hA⟩ := exists_avgBounds hβ hin.pair hin.ratio
  obtain ⟨C, hC, hscale⟩ := hA.exists_blockScale_sq_le hβ
  have hK := hA.K_pos hβ
  refine ⟨√(C * K) / lam ^ 3, by positivity, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := by
    refine le_trans ?_ hR
    rw [one_le_inv₀ hlam]
    linarith
  have hR0 : 0 < R := by linarith
  have hlR : 1 ≤ lam * R := by
    rw [inv_le_iff_one_le_mul₀ hlam] at hR
    linarith
  set a := ⌊lam * R⌋₊ with ha
  have ha1 : 1 ≤ a := Nat.le_floor (by simpa using hlR)
  have haR : a ≤ ⌊R⌋₊ := Nat.floor_mono (by nlinarith)
  have hAa := avg_pos hβ ha1
  have hs : 0 < criticalScale R := blockScale_pos hβ hR1
  have hsq : criticalScale R ^ 2 ≤ C * (R ^ 6 * avg criticalCoupling ⌊R⌋₊) := hscale R hR1
  have hN : (lam * R) ^ 3 ≤ (((2 * a + 1) ^ 3 : ℕ) : ℝ) := by
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have h1 := Nat.lt_floor_add_one (lam * R)
    rw [← ha] at h1
    have h2 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  have hroot : criticalScale R ≤ √(C * K) * R ^ 3 * √(avg criticalCoupling a) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hAa.le]
    refine hsq.trans ?_
    calc C * (R ^ 6 * avg criticalCoupling ⌊R⌋₊)
        ≤ C * (R ^ 6 * (K * avg criticalCoupling a)) := by
          have := hA.avg_le hβ ha1 haR
          gcongr
      _ = C * K * (R ^ 3) ^ 2 * avg criticalCoupling a := by ring
  have hS : 0 < √(avg criticalCoupling a) := Real.sqrt_pos.mpr hAa
  rw [blockCoef, ← div_eq_mul_inv, le_div_iff₀ hs, inv_mul_le_iff₀ (by positivity)]
  calc criticalScale R ≤ √(C * K) * R ^ 3 * √(avg criticalCoupling a) := hroot
    _ = (lam * R) ^ 3 * √(avg criticalCoupling a) * (√(C * K) / lam ^ 3) := by field_simp
    _ ≤ _ := by gcongr

/-- The covariance of two block spins is at most a constant times the covariance of a radial smear
and its translate by `v`, for every `v` near `z / R`. -/
theorem exists_block_le_smear {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 4) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ R : ℝ, lam⁻¹ ≤ R → ∀ (h : ℝ) (z : Site) (v : Space),
      ‖scaled R z - v‖ ≤ 1 / 2 →
      covar criticalCoupling (constField h) (cubeSpin criticalCoupling 0 ⌊lam * R⌋₊)
          (cubeSpin criticalCoupling z ⌊lam * R⌋₊)
        ≤ κ * covar criticalCoupling (constField h)
            (fun σ => blockField (criticalScale R) R σ radialTest)
            fun σ => blockField (criticalScale R) R σ (pullTest (translation v) radialTest) := by
  have hβ := criticalCoupling_nonneg
  have hplus := hin.tendsto_plus
  obtain ⟨κ, hκ, hcoef⟩ := exists_blockCoef_le hin hlam hlam1
  refine ⟨κ * κ, by positivity, fun R hR h z v hv => ?_⟩
  have hR1 : 1 ≤ R := by
    refine le_trans ?_ hR
    rw [one_le_inv₀ hlam]
    linarith
  have hR0 : 0 < R := by linarith
  have hs : 0 < criticalScale R := blockScale_pos hβ hR1
  have hsi : 0 ≤ (criticalScale R)⁻¹ := (inv_pos.mpr hs).le
  have hc := hcoef R hR
  -- the two blocks lie where the tests are one
  have hone : ∀ (z : Site) (v : Space), ‖scaled R z - v‖ ≤ 1 / 2 →
      closedCube z ⌊lam * R⌋₊ ⊆ testSites (pullTest (translation v) radialTest) R ∧
      ∀ x ∈ closedCube z ⌊lam * R⌋₊, blockCoef criticalCoupling ⌊lam * R⌋₊
        ≤ κ * ((criticalScale R)⁻¹ * pullTest (translation v) radialTest (scaled R x)) :=
    fun z v hv => by
      refine ⟨fun x hx => (mem_testSites (hasCompactSupport_pullTest _
        hasCompactSupport_radialTest) hR0).mpr ?_, fun x hx => ?_⟩
      · rw [translate_eq_one hlam hlam1 hR0 hv hx]
        exact one_ne_zero
      · rw [translate_eq_one hlam hlam1 hR0 hv hx, mul_one]
        exact hc
  have h0 := hone 0 0 (by
    have : scaled R 0 = 0 := by ext i; simp [scaled]
    rw [this, sub_zero, norm_zero]
    norm_num)
  rw [translation_zero_test] at h0
  have hz := hone z v hv
  have hsup := hasCompactSupport_pullTest (translation v) hasCompactSupport_radialTest
  rw [cubeSpin_eq, cubeSpin_eq]
  refine (covar_linearSum_mono hβ hplus h
    (d' := fun x => κ * ((criticalScale R)⁻¹ * radialTest (scaled R x)))
    (e' := fun x => κ * ((criticalScale R)⁻¹ * pullTest (translation v) radialTest (scaled R x)))
    h0.1 hz.1 (fun _ => blockCoef_nonneg _ _)
    (fun x => mul_nonneg hκ.le (mul_nonneg hsi (radialTest_nonneg _)))
    (fun x => mul_nonneg hκ.le (mul_nonneg hsi (radialTest_nonneg _))) h0.2 hz.2).trans
    (le_of_eq ?_)
  rw [smear_eq_linearSum _ hR1 hasCompactSupport_radialTest, smear_eq_linearSum _ hR1 hsup,
    covar_linearSum_linearSum hβ hplus, covar_linearSum_linearSum hβ hplus, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Two blocks at a large distance. -/
theorem exists_block_far (hbounds : PairBounds) {t : ℝ} (ht : 0 < t) {lam : ℝ} (hlam : 0 < lam)
    (hlam1 : lam ≤ 1 / 4) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ z : Site, 2 * R ≤ ‖z‖ →
      covar criticalCoupling (constField (t / criticalScale R))
          (cubeSpin criticalCoupling 0 ⌊lam * R⌋₊) (cubeSpin criticalCoupling z ⌊lam * R⌋₊)
        ≤ C * Real.exp (-(c * (‖z‖ / R))) := by
  have hβ := criticalCoupling_nonneg
  have hplus := hin.tendsto_plus
  obtain ⟨c, C, R₀, hc, hC, hb⟩ := hbounds t t ht le_rfl
  obtain ⟨ε, K, hA⟩ := exists_avgBounds hβ hin.pair hin.ratio
  have hK := hA.K_pos hβ
  refine ⟨c / 2, C * K, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max R₀ lam⁻¹)] with R hR z hz
  have hR0 : R₀ ≤ R := (le_max_left _ _).trans hR
  have hRl : lam⁻¹ ≤ R := (le_max_right _ _).trans hR
  have hR1 : 1 ≤ R := by
    refine le_trans ?_ hRl
    rw [one_le_inv₀ hlam]
    linarith
  have hRpos : 0 < R := by linarith
  have hlR : 1 ≤ lam * R := by
    rw [inv_le_iff_one_le_mul₀ hlam] at hRl
    linarith
  set a := ⌊lam * R⌋₊ with ha
  have ha1 : 1 ≤ a := Nat.le_floor (by simpa using hlR)
  have haR : a ≤ ⌊R⌋₊ := Nat.floor_mono (by nlinarith)
  have haR' : (a : ℝ) ≤ R / 4 := (Nat.floor_le (by positivity)).trans (by nlinarith)
  have hAa := avg_pos hβ ha1
  have habs : |t| = t := abs_of_pos ht
  refine (covar_cubeSpin_le hβ hplus (t / criticalScale R) ha1
    (κ := C * avg criticalCoupling ⌊R⌋₊ * Real.exp (-(c / 2 * (‖z‖ / R))))
    fun x hx y hy => ?_).trans ?_
  · -- every pair is far apart
    have hx1 : ‖x‖ ≤ a := by
      rw [← dist_zero_right]
      exact mem_closedCube.mp hx
    have hy1 : ‖z - y‖ ≤ a := by
      rw [← dist_eq_norm, dist_comm]
      exact mem_closedCube.mp hy
    have hfar : ‖z‖ / 2 ≤ ‖y - x‖ := by
      have h1 : ‖z‖ ≤ ‖z - y‖ + ‖y - x‖ + ‖x‖ := by
        calc ‖z‖ = ‖(z - y) + (y - x) + x‖ := by congr 1; abel
          _ ≤ ‖(z - y) + (y - x)‖ + ‖x‖ := norm_add_le _ _
          _ ≤ _ := by gcongr; exact norm_add_le _ _
      linarith
    have h1 := (hb t R habs.ge habs.le hR0 (y - x)).2
    rw [max_eq_right (by linarith : (1 : ℝ) ≤ ‖y - x‖),
      min_eq_right (by linarith : R ≤ ‖y - x‖)] at h1
    refine le_trans h1 ?_
    have hexp : Real.exp (-(c * ‖y - x‖ / R)) ≤ Real.exp (-(c / 2 * (‖z‖ / R))) := by
      rw [Real.exp_le_exp, neg_le_neg_iff]
      calc c / 2 * (‖z‖ / R) = c * (‖z‖ / 2) / R := by ring
        _ ≤ c * ‖y - x‖ / R := by gcongr
    have hreal : realAverage criticalCorr R ≤ avg criticalCoupling ⌊R⌋₊ := realAverage_le_avg hβ hR1
    have hAR : 0 ≤ avg criticalCoupling ⌊R⌋₊ := (avg_pos hβ (ha1.trans haR)).le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hreal hC.le) hexp (Real.exp_pos _).le
      (by positivity)
  · rw [div_le_iff₀ hAa]
    have h1 := hA.avg_le hβ ha1 haR
    calc C * avg criticalCoupling ⌊R⌋₊ * Real.exp (-(c / 2 * (‖z‖ / R)))
        ≤ C * (K * avg criticalCoupling a) * Real.exp (-(c / 2 * (‖z‖ / R))) := by gcongr
      _ = _ := by ring

end Critical

end IsingMag

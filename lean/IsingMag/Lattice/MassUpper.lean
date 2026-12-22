-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.LimitLaw
public import IsingMag.Lattice.MassGap
public import IsingMag.Lattice.MirrorDecay
public import IsingMag.Lattice.PairBounds
public import IsingMag.Lattice.UniformMixing

/-!
# The upper bound for the lattice mass in magnetic units

* `smearCov_decay`: for a Lipschitz function of finitely many smears in the half space, the
  covariance of its mirror image and its translate decays on the lattice at least with the rate of
  the lattice mass, without a further constant.
* `fieldCov_two_le`: if `R` times the lattice mass exceeds `ν` for arbitrarily large `R`, then the
  covariances in the limit law decay with the rate `ν`.
* `mass_le_gap`: `R` times the lattice mass is eventually at most `ν`, for every `ν` above the gap
  of the limit law.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace NNReal

namespace IsingMag

variable {Δ : ℝ}

/-! ### The covariances on the lattice and in the limit -/

/-- The covariance of `φ` of the reflected tests and `φ` of the tests moved by the time `u`. -/
noncomputable def fieldCov (μ : Measure TemperedField) {n : ℕ} (f : Fin n → 𝓢(Space, ℝ))
    (φ : (Fin n → ℝ) → ℝ) (u : ℝ) : ℝ :=
  (∫ T, φ (fun i => T (pullTest timeReflection (f i)))
      * φ (fun i => T (pullTest (timeShift u) (f i))) ∂μ)
    - (∫ T, φ (fun i => T (pullTest timeReflection (f i))) ∂μ)
      * ∫ T, φ (fun i => T (pullTest (timeShift u) (f i))) ∂μ

/-- The same covariance for the field `X_R` in the state at the field `t / s_R`. -/
noncomputable def smearCov (t R : ℝ) {n : ℕ} (f : Fin n → 𝓢(Space, ℝ)) (φ : (Fin n → ℝ) → ℝ)
    (u : ℝ) : ℝ :=
  covar criticalCoupling (constField (t / criticalScale R))
    (fun σ => φ fun i => blockField (criticalScale R) R σ (pullTest timeReflection (f i)))
    fun σ => φ fun i => blockField (criticalScale R) R σ (pullTest (timeShift u) (f i))

theorem tendsto_smearCov (hlaw : LawConvergence) (t : ℝ) {n : ℕ} (f : Fin n → 𝓢(Space, ℝ))
    {φ : (Fin n → ℝ) → ℝ} (hφ : Continuous φ) {B : ℝ} (hB : ∀ y, |φ y| ≤ B) (u : ℝ) :
    Tendsto (fun R => smearCov t R f φ u) atTop
      (𝓝 (fieldCov (magneticLimit t : Measure TemperedField) f φ u)) := by
  have hXc : Continuous fun T : TemperedField => φ fun i => T (pullTest timeReflection (f i)) :=
    hφ.comp (continuous_smears _)
  have hYc : Continuous fun T : TemperedField => φ fun i => T (pullTest (timeShift u) (f i)) :=
    hφ.comp (continuous_smears _)
  have h1 := tendsto_integral_law hlaw t
    (G := fun T => φ (fun i => T (pullTest timeReflection (f i)))
      * φ fun i => T (pullTest (timeShift u) (f i))) (hXc.mul hYc) (C := B * B) fun T => by
      rw [abs_mul]
      exact mul_le_mul (hB _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hB fun _ => 0))
  have h2 := tendsto_integral_law hlaw t hXc fun T => hB _
  have h3 := tendsto_integral_law hlaw t hYc fun T => hB _
  exact (h1.sub (h2.mul h3)).congr fun R =>
    (covar_eq criticalCoupling _ (hXc.comp (blockField_continuous _ _))
      (hYc.comp (blockField_continuous _ _))).symm

/-! ### The decay on the lattice -/

theorem shift_scaled {R : ℝ} (n : ℕ) (z : Site) :
    timeShift (n / R) (scaled R (z + axisPoint n)) = scaled R z := by
  ext i
  rw [timeShift_coord]
  by_cases hi : i = 0
  · subst hi
    simp only [scaled, Pi.add_apply, axisPoint_apply_zero, ite_true]
    push_cast
    ring
  · simp [scaled, axisPoint, hi]

/-- The block field of the configuration seen from `n e₁` is the block field moved by the time
`n / R`. -/
theorem blockField_timeStep (s : ℝ) {R : ℝ} (hR : 1 ≤ R) (n : ℕ) (σ : Site → Bool) :
    blockField s R (timeStep n σ) = pullField (timeShift (n / R)) (blockField s R σ) := by
  refine field_ext fun f => ?_
  rw [pullField_apply, blockField_eq_tsum s hR, blockField_eq_tsum s hR,
    ← (Equiv.addRight (axisPoint n)).tsum_eq fun z =>
      pullTest (timeShift (n / R)) f (scaled R z) * spin (σ z)]
  congr 1
  refine tsum_congr fun z => ?_
  rw [Equiv.coe_addRight, pullTest_apply, shift_scaled]
  rfl

/-- The covariances of Lipschitz functions of smears decay on the lattice at least with the rate of
the lattice mass, without a further constant. -/
theorem smearCov_decay (hin : CriticalInputs Δ) {t : ℝ} (ht : 0 < t) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ {n : ℕ} (f : Fin n → 𝓢(Space, ℝ)),
      (∀ i, HasCompactSupport (f i)) → (∀ i, tsupport (f i) ⊆ {x | 0 < x 0}) →
      ∀ (φ : (Fin n → ℝ) → ℝ) (K : ℝ≥0), LipschitzWith K φ → ∀ i : ℕ,
        0 ≤ smearCov t R f φ 0 ∧
        smearCov t R f φ ((2 * i : ℕ) / R)
          ≤ Real.exp (-(2 * i * latticeMass (t / criticalScale R))) * smearCov t R f φ 0 := by
  classical
  have hβ := criticalCoupling_nonneg
  have hplus := hin.tendsto_plus
  obtain ⟨c, C, R₀, hc, -, hmass⟩ :=
    axis_mass hin (pair_bounds hin (pair_decay hin)) t t ht le_rfl
  refine ⟨max 1 R₀, le_max_left _ _, fun R hR {n} f hf hf' φ K hφ i => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRpos : 0 < R := by linarith
  have habs : |t| = t := abs_of_pos ht
  obtain ⟨hlim, hlow, -⟩ := hmass t R habs.ge habs.le ((le_max_right _ _).trans hR)
  have hμ : 0 < latticeMass (t / criticalScale R) := lt_of_lt_of_le (div_pos hc hRpos) hlow
  have hs : 0 < criticalScale R := blockScale_pos hβ hR1
  obtain ⟨ρ, M, -, hM0, -, hM⟩ := exists_ball_bound f hf
  set A : Finset Site := Finset.univ.biUnion fun j => testSites (f j) R with hAdef
  have hdom := dominated_smear hf hM0 hM hs hR1 (A := A)
    (fun j => Finset.subset_biUnion_of_mem (fun j => testSites (f j) R) (Finset.mem_univ j)) hφ
  have hA : ∀ z ∈ A, 0 < z 0 := fun z hz => by
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hz
    have h1 : 0 < scaled R z 0 := hf' j (subset_tsupport _ ((mem_testSites (hf j) hRpos).mp hj))
    have h2 : 0 < (z 0 : ℝ) / R := h1
    have h3 : (0 : ℝ) < (z 0 : ℝ) := (div_pos_iff_of_pos_right hRpos).mp h2
    exact_mod_cast h3
  have key := mirror_covar_decay hβ hplus hμ hlim hdom hA i
  have hmirror : (fun σ : Site → Bool => φ fun j =>
      blockField (criticalScale R) R (fun z => σ (mirror z)) (f j))
      = fun σ => φ fun j => blockField (criticalScale R) R σ (pullTest timeReflection (f j)) := by
    funext σ
    rw [blockField_mirror _ hR1]
    rfl
  have hstep : (fun σ : Site → Bool => φ fun j =>
      blockField (criticalScale R) R (timeStep (2 * i) σ) (f j))
      = fun σ => φ fun j => blockField (criticalScale R) R σ
        (pullTest (timeShift ((2 * i : ℕ) / R)) (f j)) := by
    funext σ
    rw [blockField_timeStep _ hR1]
    rfl
  have hzero : ∀ j, pullTest (timeShift 0) (f j) = f j := fun j => by
    ext x
    rw [pullTest_apply, shift_zero]
  simp only [smearCov, hzero]
  rw [← hmirror, ← hstep]
  exact key

/-! ### Rounding of the time -/

/-- The mean of the absolute value of a smear is at most a constant times a continuous seminorm. -/
theorem exists_abs_blockField_le (hin : CriticalInputs Δ) (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : 𝓢(Space, ℝ),
      stateExpect criticalCoupling (constField (t / criticalScale R))
        (fun σ => |blockField (criticalScale R) R σ f|) ≤ C * decaySeminorm f := by
  have hβ := criticalCoupling_nonneg
  obtain ⟨C, hC0, hC⟩ := exists_abs_smear_le hβ hin.limit.toZeroFieldMoments hin.plus |t|
    (abs_nonneg t)
  refine ⟨C, hC0, fun R hR f => ?_⟩
  have hs : 0 < criticalScale R := blockScale_pos hβ hR
  have h1 := hC R (decaySeminorm f) 0 (constField (t / criticalScale R))
    (smearCoef criticalCoupling R f) hR (apply_nonneg _ _) (fun z => by
      rw [abs_div, abs_of_pos hs]
      exact le_rfl) (isSmear_smearCoef hβ hR fun x => by
        rw [sub_zero]
        exact abs_le_decaySeminorm f x)
  simp only [blockField_apply hR]
  exact h1

theorem abs_stateExpect_mul_le (β : ℝ) (g : Site → ℝ) {X Z : (Site → Bool) → ℝ} (hX : Continuous X)
    (hZ : Continuous Z) {B : ℝ} (hB : ∀ σ, |X σ| ≤ B) :
    |stateExpect β g fun σ => X σ * Z σ| ≤ B * stateExpect β g fun σ => |Z σ| := by
  have h1 : stateExpect β g (fun σ => B * |Z σ|) = B * stateExpect β g fun σ => |Z σ| :=
    integral_const_mul _ _
  rw [← h1]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (integrable_of_continuous (hX.mul hZ).abs _)
    (integrable_of_continuous (continuous_const.mul hZ.abs) _) fun σ => ?_)
  change |X σ * Z σ| ≤ B * |Z σ|
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hB σ) (abs_nonneg _)

/-- A small change of the time changes the covariance on the lattice by little, uniformly in `R`. -/
theorem tendsto_smearCov_sub (hin : CriticalInputs Δ) (t : ℝ) {n : ℕ} (f : Fin n → 𝓢(Space, ℝ))
    (hf : ∀ i, HasCompactSupport (f i)) {φ : (Fin n → ℝ) → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {B : ℝ} (hB : ∀ y, |φ y| ≤ B) {v : ℝ → ℝ} {u : ℝ} (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun R => |smearCov t R f φ (v R) - smearCov t R f φ u|) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_blockField_le hin t
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB fun _ => 0)
  set p : ℝ → Fin n → ℝ := fun w i =>
    decaySeminorm (pullTest (timeShift w) (f i) - pullTest (timeShift u) (f i)) with hp
  have hlim : Tendsto (fun R => 2 * B * (K * ∑ i, C * p (v R) i)) atTop (𝓝 0) := by
    have h1 : ∀ i, Tendsto (fun R => C * p (v R) i) atTop (𝓝 0) := fun i => by
      have h2 : Continuous fun w => p w i :=
        continuous_decaySeminorm.comp ((continuous_shift (hf i)).sub continuous_const)
      have h3 : p u i = 0 := by
        simp only [hp, sub_self, map_zero]
      have h4 := ((h2.tendsto u).comp hv).const_mul C
      rwa [h3, mul_zero] at h4
    have h5 := ((tendsto_finsetSum Finset.univ fun i _ => h1 i).const_mul (K : ℝ)).const_mul (2 * B)
    simpa using h5
  refine squeeze_zero' (Eventually.of_forall fun R => abs_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with R hR
  set g : Site → ℝ := constField (t / criticalScale R) with hg
  set X : (Site → Bool) → ℝ := fun σ =>
    φ fun i => blockField (criticalScale R) R σ (pullTest timeReflection (f i)) with hX
  set Y : ℝ → (Site → Bool) → ℝ := fun w σ =>
    φ fun i => blockField (criticalScale R) R σ (pullTest (timeShift w) (f i)) with hY
  have hXc : Continuous X :=
    hφ.continuous.comp ((continuous_smears _).comp (blockField_continuous _ _))
  have hYc : ∀ w, Continuous (Y w) := fun w =>
    hφ.continuous.comp ((continuous_smears _).comp (blockField_continuous _ _))
  have hWc : ∀ k : 𝓢(Space, ℝ), Continuous fun σ => blockField (criticalScale R) R σ k := fun k =>
    (continuous_eval k).comp (blockField_continuous _ _)
  set Z : (Site → Bool) → ℝ := fun σ => Y (v R) σ - Y u σ with hZ
  have hZc : Continuous Z := (hYc _).sub (hYc _)
  -- the difference of the two covariances
  have hdiff : smearCov t R f φ (v R) - smearCov t R f φ u
      = stateExpect criticalCoupling g (fun σ => X σ * Z σ)
        - stateExpect criticalCoupling g X * stateExpect criticalCoupling g Z := by
    have h1 : stateExpect criticalCoupling g (fun σ => X σ * Z σ)
        = stateExpect criticalCoupling g (fun σ => X σ * Y (v R) σ)
          - stateExpect criticalCoupling g fun σ => X σ * Y u σ := by
      refine Eq.trans (congrArg _ (funext fun σ => ?_)) (stateExpect_sub criticalCoupling g
        (F := fun σ => X σ * Y (v R) σ) (G := fun σ => X σ * Y u σ) (hXc.mul (hYc _))
        (hXc.mul (hYc _)))
      simp only [hZ]
      ring
    have h2 : stateExpect criticalCoupling g Z
        = stateExpect criticalCoupling g (Y (v R)) - stateExpect criticalCoupling g (Y u) :=
      stateExpect_sub criticalCoupling g (hYc _) (hYc _)
    change covar criticalCoupling g X (Y (v R)) - covar criticalCoupling g X (Y u) = _
    rw [covar_eq _ _ hXc (hYc _), covar_eq _ _ hXc (hYc _), h1, h2]
    ring
  -- the mean of the absolute value of the difference
  have hZle : ∀ σ, |Z σ| ≤ K * ∑ i, |blockField (criticalScale R) R σ
      (pullTest (timeShift (v R)) (f i) - pullTest (timeShift u) (f i))| := fun σ => by
    have h1 := hφ.dist_le_mul
      (fun i => blockField (criticalScale R) R σ (pullTest (timeShift (v R)) (f i)))
      fun i => blockField (criticalScale R) R σ (pullTest (timeShift u) (f i))
    rw [Real.dist_eq] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.2)
    refine (dist_pi_le_iff (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun i => ?_
    rw [Real.dist_eq, ← map_sub]
    exact Finset.single_le_sum (f := fun i => |blockField (criticalScale R) R σ
      (pullTest (timeShift (v R)) (f i) - pullTest (timeShift u) (f i))|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hZmean : stateExpect criticalCoupling g (fun σ => |Z σ|) ≤ K * ∑ i, C * p (v R) i := by
    have h1 : stateExpect criticalCoupling g (fun σ => |Z σ|)
        ≤ stateExpect criticalCoupling g fun σ => K * ∑ i, |blockField (criticalScale R) R σ
          (pullTest (timeShift (v R)) (f i) - pullTest (timeShift u) (f i))| :=
      integral_mono (integrable_of_continuous hZc.abs _) (integrable_of_continuous
        (continuous_const.mul (continuous_finsetSum _ fun i _ => (hWc _).abs)) _) hZle
    refine h1.trans ?_
    unfold stateExpect
    rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_of_continuous (hWc _).abs _]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hC R hR _) K.2
  have hEX : |stateExpect criticalCoupling g X| ≤ B := by
    have h1 := norm_integral_le_of_norm_le_const
      (μ := (fieldState criticalCoupling g : Measure (Site → Bool))) (f := X) (C := B)
      (Eventually.of_forall fun σ => hB _)
    rwa [probReal_univ, mul_one] at h1
  have hEZ : |stateExpect criticalCoupling g Z| ≤ stateExpect criticalCoupling g fun σ => |Z σ| :=
    abs_integral_le_integral_abs
  have hE0 : 0 ≤ stateExpect criticalCoupling g fun σ => |Z σ| :=
    integral_nonneg fun σ => abs_nonneg _
  rw [hdiff]
  calc |stateExpect criticalCoupling g (fun σ => X σ * Z σ)
        - stateExpect criticalCoupling g X * stateExpect criticalCoupling g Z|
      ≤ |stateExpect criticalCoupling g fun σ => X σ * Z σ|
        + |stateExpect criticalCoupling g X * stateExpect criticalCoupling g Z| := abs_sub _ _
    _ ≤ B * stateExpect criticalCoupling g (fun σ => |Z σ|)
        + B * stateExpect criticalCoupling g fun σ => |Z σ| := by
        refine add_le_add (abs_stateExpect_mul_le _ _ hXc hZc fun σ => hB _) ?_
        rw [abs_mul]
        exact mul_le_mul hEX hEZ (abs_nonneg _) hB0
    _ = 2 * B * stateExpect criticalCoupling g fun σ => |Z σ| := by ring
    _ ≤ 2 * B * (K * ∑ i, C * p (v R) i) := mul_le_mul_of_nonneg_left hZmean (by positivity)

/-! ### The limit -/

/-- If `R` times the lattice mass exceeds `ν` for arbitrarily large `R`, then the covariances of the
limit law at the time `2` are at most `exp (-2 ν)` times those at the time `0`. -/
theorem fieldCov_two_le (hin : CriticalInputs Δ) {t : ℝ} (ht : 0 < t) {ν : ℝ}
    (hfreq : ∃ᶠ R : ℝ in atTop, ν < R * latticeMass (t / criticalScale R)) {n : ℕ}
    (f : Fin n → 𝓢(Space, ℝ)) (hf : ∀ i, HasCompactSupport (f i))
    (hf' : ∀ i, tsupport (f i) ⊆ {x | 0 < x 0}) {φ : (Fin n → ℝ) → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) {B : ℝ} (hB : ∀ y, |φ y| ≤ B) :
    fieldCov (magneticLimit t : Measure TemperedField) f φ 2
      ≤ Real.exp (-(2 * ν)) * fieldCov (magneticLimit t : Measure TemperedField) f φ 0 := by
  have hlaw := law_convergence hin
  obtain ⟨R₁, hR₁, hdecay⟩ := smearCov_decay hin ht
  set v : ℝ → ℝ := fun R => ((2 * ⌊R⌋₊ : ℕ) : ℝ) / R with hv
  have hvlim : Tendsto v atTop (𝓝 2) := by
    have h1 := (tendsto_nat_floor_div_atTop (R := ℝ)).const_mul 2
    rw [mul_one] at h1
    refine h1.congr fun R => ?_
    simp only [hv]
    push_cast
    ring
  have hexp : Tendsto (fun R => Real.exp (-(v R * ν))) atTop (𝓝 (Real.exp (-(2 * ν)))) :=
    (Real.continuous_exp.tendsto _).comp (hvlim.mul_const ν).neg
  have hright := (hexp.mul (tendsto_smearCov hlaw t f hφ.continuous hB 0)).add
    (tendsto_smearCov_sub hin t f hf hφ hB hvlim)
  rw [add_zero] at hright
  refine le_of_tendsto_of_tendsto_of_frequently (tendsto_smearCov hlaw t f hφ.continuous hB 2)
    hright ((hfreq.and_eventually (eventually_ge_atTop R₁)).mono fun R hR => ?_)
  obtain ⟨hRν, hRR⟩ := hR
  have hRpos : 0 < R := by linarith
  obtain ⟨h0, h1⟩ := hdecay R hRR f hf hf' φ K hφ ⌊R⌋₊
  have h2 : Real.exp (-(2 * ⌊R⌋₊ * latticeMass (t / criticalScale R))) ≤ Real.exp (-(v R * ν)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have h3 : v R * (R * latticeMass (t / criticalScale R))
        = 2 * ⌊R⌋₊ * latticeMass (t / criticalScale R) := by
      simp only [hv]
      push_cast
      field_simp
    rw [← h3]
    exact mul_le_mul_of_nonneg_left hRν.le (by positivity)
  have h4 := neg_abs_le (smearCov t R f φ (v R) - smearCov t R f φ 2)
  have h5 := h1.trans (mul_le_mul_of_nonneg_right h2 h0)
  change smearCov t R f φ (v R) ≤ _ at h5
  linarith

/-! ### The Hilbert space -/

theorem shiftCylinder_zero (F : halfSpaceCylinders) : shiftCylinder 0 F = F :=
  Subtype.ext (funext fun T => by rw [shiftCylinder_apply le_rfl, pullField_shift_zero])

/-- The real part of the diagonal form of a centred cylinder is the sum of the covariances of its
real and imaginary part. -/
theorem re_fieldForm_shift {μ : Measure TemperedField} (h : IsReflectionLaw μ)
    {F : halfSpaceCylinders} {n : ℕ} {f : Fin n → 𝓢(Space, ℝ)} {φ : (Fin n → ℝ) → ℂ}
    (hφ : Continuous φ) {B : ℝ} (hB : ∀ y, ‖φ y‖ ≤ B) (hF : F.1 = fun T => φ fun i => T (f i))
    (hmean : ∫ T, F.1 T ∂μ = 0) {u : ℝ} (hu : 0 ≤ u) :
    (fieldForm μ F (shiftCylinder u F)).re
      = fieldCov μ f (fun y => (φ y).re) u + fieldCov μ f (fun y => (φ y).im) u := by
  have := h.prob
  set X : TemperedField → Fin n → ℝ := fun T i => T (pullTest timeReflection (f i)) with hX
  set Y : TemperedField → Fin n → ℝ := fun T i => T (pullTest (timeShift u) (f i)) with hY
  have hXc : Continuous X := continuous_smears _
  have hYc : Continuous Y := continuous_smears _
  have hmeanY : ∫ T, φ (Y T) ∂μ = 0 := by
    rw [← hmean, ← integral_map_field (continuous_pullField (timeShift u)) (h.shift u)
      (cylinder_mem F).continuous, hF]
    rfl
  have hYint : Integrable (fun T => φ (Y T)) μ :=
    integrable_field (hφ.comp hYc) (fun T => hB _) μ
  have hmeanRe : ∫ T, (φ (Y T)).re ∂μ = 0 := by
    have h1 := Complex.reCLM.integral_comp_comm hYint
    rw [hmeanY] at h1
    simpa using h1
  have hmeanIm : ∫ T, (φ (Y T)).im ∂μ = 0 := by
    have h1 := Complex.imCLM.integral_comp_comm hYint
    rw [hmeanY] at h1
    simpa using h1
  have hprod : ∀ p : ℂ → ℝ, Continuous p → (∀ z, |p z| ≤ ‖z‖) →
      Integrable (fun T => p (φ (X T)) * p (φ (Y T))) μ :=
    fun p hp hp' => integrable_field
      ((hp.comp (hφ.comp hXc)).mul (hp.comp (hφ.comp hYc))) (C := B * B) (fun T => by
        change ‖p (φ (X T)) * p (φ (Y T))‖ ≤ B * B
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hp' _).trans (hB _)) ((hp' _).trans (hB _)) (abs_nonneg _)
          ((norm_nonneg _).trans (hB fun _ => 0))) μ
  have hform : fieldForm μ F (shiftCylinder u F) = ∫ T, conj (φ (X T)) * φ (Y T) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun T => ?_)
    simp only [shiftCylinder_apply hu, hF]
    rfl
  have hint : Integrable (fun T => conj (φ (X T)) * φ (Y T)) μ :=
    integrable_field ((Complex.continuous_conj.comp (hφ.comp hXc)).mul (hφ.comp hYc)) (C := B * B)
      (fun T => by
        change ‖conj (φ (X T)) * φ (Y T)‖ ≤ B * B
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (hB _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hB fun _ => 0))) μ
  have hre : fieldCov μ f (fun y => (φ y).re) u = ∫ T, (φ (X T)).re * (φ (Y T)).re ∂μ := by
    change _ - _ * ∫ T, (φ (Y T)).re ∂μ = _
    rw [hmeanRe, mul_zero, sub_zero]
  have him : fieldCov μ f (fun y => (φ y).im) u = ∫ T, (φ (X T)).im * (φ (Y T)).im ∂μ := by
    change _ - _ * ∫ T, (φ (Y T)).im ∂μ = _
    rw [hmeanIm, mul_zero, sub_zero]
  rw [hform, hre, him, ← integral_add (hprod _ Complex.continuous_re Complex.abs_re_le_norm)
    (hprod _ Complex.continuous_im Complex.abs_im_le_norm)]
  refine (Complex.reCLM.integral_comp_comm hint).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun T => ?_)
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **The upper bound for the lattice mass in magnetic units.**  For every `ν` above the gap of the
limit law, `R` times the lattice mass at the field `t / s_R` is at most `ν` for all large `R`. -/
theorem mass_le_gap {Δ : ℝ} (hin : CriticalInputs Δ) {t : ℝ} (ht : 0 < t) {m : ℝ}
    (hgap : HasMassGap (magneticLimit t) m) {ν : ℝ} (hν : m < ν) :
    ∀ᶠ R : ℝ in atTop, R * latticeMass (t / criticalScale R) ≤ ν := by
  by_contra hcon
  have hfreq : ∃ᶠ R : ℝ in atTop, ν < R * latticeMass (t / criticalScale R) :=
    (not_eventually.mp hcon).mono fun R hR => not_le.mp hR
  obtain ⟨H, i₁, i₂, i₃, vec, T, hT, -, hlub⟩ := hgap
  set μ : Measure TemperedField := (magneticLimit t : Measure TemperedField) with hμ
  have h : IsReflectionLaw μ :=
    isReflectionLaw_limit hin (law_convergence hin) (euclidean_invariance hin) t
  -- the vectors of centred Lipschitz cylinders
  have hdense : ∀ v ∈ centredVectors μ vec, ‖T 1 v‖ ≤ Real.exp (-ν) * ‖v‖ := by
    rintro v ⟨F, ⟨n, f, φ, K, hf, hf', hφ, ⟨B, hB⟩, hFφ⟩, hmean, rfl⟩
    have hre : LipschitzWith (‖Complex.reCLM‖₊ * K) fun y => (φ y).re :=
      Complex.reCLM.lipschitzWith.comp hφ
    have him : LipschitzWith (‖Complex.imCLM‖₊ * K) fun y => (φ y).im :=
      Complex.imCLM.lipschitzWith.comp hφ
    have h1 := fieldCov_two_le hin ht hfreq f hf hf' hre
      fun y => (Complex.abs_re_le_norm _).trans (hB y)
    have h2 := fieldCov_two_le hin ht hfreq f hf hf' him
      fun y => (Complex.abs_im_le_norm _).trans (hB y)
    have hform : (fieldForm μ F (shiftCylinder 2 F)).re
        ≤ Real.exp (-(2 * ν)) * (fieldForm μ F (shiftCylinder 0 F)).re := by
      rw [re_fieldForm_shift h hφ.continuous hB hFφ hmean zero_le_two,
        re_fieldForm_shift h hφ.continuous hB hFφ hmean le_rfl, mul_add]
      exact add_le_add h1 h2
    have hnorm : ∀ w : H, ‖w‖ ^ 2 = (⟪w, w⟫_ℂ).re := fun w =>
      (inner_self_eq_norm_sq (𝕜 := ℂ) w).symm
    have hleft : ‖T 1 (vec F)‖ ^ 2 = (fieldForm μ F (shiftCylinder 2 F)).re := by
      have h3 : T 1 (T 1 (vec F)) = vec (shiftCylinder 2 F) := by
        rw [← ContinuousLinearMap.comp_apply, ← hT.semigroup 1 1 zero_le_one zero_le_one,
          one_add_one_eq_two]
        exact hT.shift 2 zero_le_two F _ (shiftCylinder_apply zero_le_two F)
      rw [hnorm, hT.symmetric 1 zero_le_one, h3, hT.inner_vec]
      rfl
    have hright : ‖vec F‖ ^ 2 = (fieldForm μ F (shiftCylinder 0 F)).re := by
      rw [hnorm, hT.inner_vec, shiftCylinder_zero]
      rfl
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hleft, mul_pow, hright, ← Real.exp_nat_mul]
    refine hform.trans (le_of_eq ?_)
    congr 2
    push_cast
    ring
  -- the whole complement of the vacuum
  have hall : ∀ v, ⟪vec oneCylinder, v⟫_ℂ = 0 → ‖T 1 v‖ ≤ Real.exp (-ν) * ‖v‖ := fun v hv =>
    closure_minimal hdense
      (isClosed_le (T 1).continuous.norm (continuous_const.mul continuous_norm))
      (mem_closure_centred h hT hv)
  have hexp : Real.exp (-(m * 1)) ≤ Real.exp (-ν) := (hlub 1 zero_le_one).2 (by
    rintro r ⟨v, hv, hv1, rfl⟩
    exact (hall v hv).trans (mul_le_of_le_one_right (Real.exp_pos _).le hv1))
  rw [Real.exp_le_exp] at hexp
  linarith

end IsingMag

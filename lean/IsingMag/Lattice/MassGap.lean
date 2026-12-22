-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.CylinderDecay
public import IsingMag.Lattice.GapTransport

/-!
# The mass gap of the magnetic field

* `exists_correlated_cylinder`: some cylinder is correlated with its reflection, so the orthogonal
  complement of the vacuum is not zero.
* `exists_gap_one`: simple vacuum and gap at `t = 1`.
* `exists_mass_gap`: simple vacuum and gap `|t| ^ (1 / y_h) m₁` for every `t ≠ 0`.

Reflection positivity itself is `reflection_positivity`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace ContDiff

namespace IsingMag

/-- The limit laws are reflection positive and invariant. -/
theorem isReflectionLaw_limit {Δ : ℝ} (hin : CriticalInputs Δ) (hlaw : LawConvergence)
    (heuc : EuclideanInvariance) (t : ℝ) :
    IsReflectionLaw (magneticLimit t : Measure TemperedField) :=
  ⟨inferInstance, heuc t timeReflection, fun u => heuc t (timeShift u), fun F hF =>
    (reflection_positivity hin hlaw t F hF).1⟩

/-- A nonnegative smooth test with compact support in the half space that is not zero. -/
theorem exists_time_bump : ∃ f : 𝓢(Space, ℝ), HasCompactSupport f ∧
    tsupport f ⊆ {x | 0 < x 0} ∧ (∀ x, 0 ≤ f x) ∧ ∃ x, f x ≠ 0 := by
  let centre : Space := EuclideanSpace.single 0 2
  let bump : ContDiffBump centre := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hsupp : HasCompactSupport (bump : Space → ℝ) := bump.hasCompactSupport
  have hsmooth : ContDiff ℝ ∞ (bump : Space → ℝ) := bump.contDiff
  refine ⟨hsupp.toSchwartzMap hsmooth, hsupp, ?_, fun x => bump.nonneg, centre, ?_⟩
  · change tsupport (bump : Space → ℝ) ⊆ _
    rw [bump.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have h1 : |x 0 - centre 0| ≤ 1 :=
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (x - centre) 0)).trans hx
    have h2 : centre 0 = 2 := by simp [centre]
    rw [h2, abs_le] at h1
    change 0 < x 0
    linarith [h1.1]
  · change bump centre ≠ 0
    rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)]
    exact one_ne_zero

theorem integral_law_eq_smearExpect (R t : ℝ) {G : TemperedField → ℝ} (hG : Continuous G) :
    ∫ T, G T ∂(magneticLaw R t : Measure TemperedField) = smearExpect t R G := by
  change ∫ T, G T ∂((criticalState (t / criticalScale R) : Measure (Site → Bool)).map
    (blockField (criticalScale R) R)) = _
  rw [integral_map (blockField_continuous _ _).measurable.aemeasurable hG.aestronglyMeasurable]
  rfl

/-- The covariance of a nonnegative smear with its reflection is positive in the limit law. -/
theorem exists_correlated_smear {Δ : ℝ} (hin : CriticalInputs Δ) (hmom : MomentConvergence)
    (hbounds : PairBounds) {f : 𝓢(Space, ℝ)} (hf : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x)
    (hne : ∃ x, f x ≠ 0) :
    (∫ T : TemperedField, T (pullTest timeReflection f)
        ∂(magneticLimit 1 : Measure TemperedField))
        * (∫ T : TemperedField, T f ∂(magneticLimit 1 : Measure TemperedField))
      < ∫ T : TemperedField, T (pullTest timeReflection f) * T f
        ∂(magneticLimit 1 : Measure TemperedField) := by
  obtain ⟨x, hx⟩ := hne
  have hg := hasCompactSupport_pullTest timeReflection hf
  have hfi : 0 < ∫ x, f x :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hf hf0 hx
  have hgi : 0 < ∫ x, pullTest timeReflection f x :=
    (pullTest timeReflection f).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hg
      (fun x => hf0 _) (x := timeReflection x)
      (by rwa [pullTest_apply, timeReflection_involutive])
  obtain ⟨κ, hκ, hlow⟩ := exists_smear_cov_lower hin hbounds hg hf (fun x => hf0 _) hf0 hgi hfi
  have h1 : ∀ k : 𝓢(Space, ℝ), Tendsto (fun R => smearExpect 1 R fun T => T k) atTop
      (𝓝 (∫ T : TemperedField, T k ∂(magneticLimit 1 : Measure TemperedField))) := fun k => by
    have h := (hmom 1 1 ![k]).2 (fun _ => 1) tendsto_const_nhds
    simp only [Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero,
      Matrix.cons_val_fin_one] at h
    exact h.congr fun R => integral_law_eq_smearExpect R 1 (continuous_eval k)
  have h2 : Tendsto (fun R => smearExpect 1 R fun T => T (pullTest timeReflection f) * T f) atTop
      (𝓝 (∫ T : TemperedField, T (pullTest timeReflection f) * T f
        ∂(magneticLimit 1 : Measure TemperedField))) := by
    have h := (hmom 1 2 ![pullTest timeReflection f, f]).2 (fun _ => 1) tendsto_const_nhds
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact h.congr fun R =>
      integral_law_eq_smearExpect R 1 ((continuous_eval _).mul (continuous_eval _))
  have h3 := ge_of_tendsto (h2.sub ((h1 (pullTest timeReflection f)).mul (h1 f)))
    (hlow.mono fun R hR => hR.trans_eq (covar_eq criticalCoupling _
      ((continuous_eval _).comp (blockField_continuous _ _))
      ((continuous_eval _).comp (blockField_continuous _ _))))
  linarith

/-- The truncation of a real number to `[-M, M]`. -/
def clamp (M y : ℝ) : ℝ := max (-M) (min y M)

theorem continuous_clamp (M : ℝ) : Continuous (clamp M) := by
  unfold clamp
  fun_prop

theorem abs_clamp_le {M : ℝ} (hM : 0 ≤ M) (y : ℝ) : |clamp M y| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem abs_clamp_le_abs {M : ℝ} (hM : 0 ≤ M) (y : ℝ) : |clamp M y| ≤ |y| := by
  refine abs_le.mpr ⟨?_, max_le (by linarith [abs_nonneg y])
    ((min_le_left _ _).trans (le_abs_self y))⟩
  rcases le_total y M with h | h
  · exact (neg_abs_le y).trans ((min_eq_left h).symm.le.trans (le_max_right _ _))
  · exact (by linarith [abs_nonneg y] : -|y| ≤ M).trans
      ((min_eq_right h).symm.le.trans (le_max_right _ _))

theorem tendsto_clamp (y : ℝ) : Tendsto (fun n : ℕ => clamp n y) atTop (𝓝 y) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |y|
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => ?_)
  have h1 : |y| ≤ n := hN.trans (by exact_mod_cast hn)
  rw [abs_le] at h1
  change y = max (-(n : ℝ)) (min y n)
  rw [min_eq_left h1.2, max_eq_right h1.1]

/-- Some cylinder is correlated with its reflection. -/
theorem exists_correlated_cylinder {Δ : ℝ} (hin : CriticalInputs Δ) (hmom : MomentConvergence)
    (heuc : EuclideanInvariance) (hbounds : PairBounds) :
    ∃ F : halfSpaceCylinders,
      ∫ T, conj (F.1 (pullField timeReflection T)) * F.1 T
          ∂(magneticLimit 1 : Measure TemperedField)
        ≠ conj (∫ T, F.1 T ∂(magneticLimit 1 : Measure TemperedField))
          * ∫ T, F.1 T ∂(magneticLimit 1 : Measure TemperedField) := by
  obtain ⟨f, hf, hf', hf0, hne⟩ := exists_time_bump
  have hcov := exists_correlated_smear hin hmom hbounds hf hf0 hne
  set μ : Measure TemperedField := (magneticLimit 1 : Measure TemperedField) with hμ
  set g := pullTest timeReflection f with hg
  have hint1 : ∀ k : 𝓢(Space, ℝ), Integrable (fun T : TemperedField => T k) μ := fun k => by
    have h := (hmom 1 1 ![k]).1
    simpa only [Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero,
      Matrix.cons_val_fin_one] using h
  have hint2 : Integrable (fun T : TemperedField => T g * T f) μ := by
    have h := (hmom 1 2 ![g, f]).1
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hclamp : ∀ (n : ℕ) (k : 𝓢(Space, ℝ)), Continuous fun T : TemperedField => clamp n (T k) :=
    fun n k => (continuous_clamp n).comp (continuous_eval k)
  have hlim1 : ∀ k : 𝓢(Space, ℝ), Tendsto (fun n : ℕ => ∫ T : TemperedField, clamp n (T k) ∂μ) atTop
      (𝓝 (∫ T : TemperedField, T k ∂μ)) := fun k =>
    tendsto_integral_of_dominated_convergence (fun T => |T k|)
      (fun n => (hclamp n k).aestronglyMeasurable) (hint1 k).abs
      (fun n => Eventually.of_forall fun T => abs_clamp_le_abs (Nat.cast_nonneg n) _)
      (Eventually.of_forall fun T => tendsto_clamp _)
  have hlim2 : Tendsto (fun n : ℕ => ∫ T : TemperedField, clamp n (T g) * clamp n (T f) ∂μ) atTop
      (𝓝 (∫ T : TemperedField, T g * T f ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun T => |T g * T f|)
      (fun n => ((hclamp n g).mul (hclamp n f)).aestronglyMeasurable) hint2.abs
      (fun n => Eventually.of_forall fun T => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (abs_clamp_le_abs (Nat.cast_nonneg n) _)
          (abs_clamp_le_abs (Nat.cast_nonneg n) _) (abs_nonneg _) (abs_nonneg _))
      (Eventually.of_forall fun T => (tendsto_clamp _).mul (tendsto_clamp _))
  obtain ⟨n, hn⟩ := (((hlim1 g).mul (hlim1 f)).eventually_lt hlim2 hcov).exists
  let F : halfSpaceCylinders := ⟨fun T => (clamp n (T f) : ℂ), 1, fun _ => f,
    fun y => (clamp n (y 0) : ℂ), fun _ => hf, fun _ => hf',
    Complex.continuous_ofReal.comp ((continuous_clamp n).comp (continuous_apply 0)),
    ⟨n, fun y => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_clamp_le (Nat.cast_nonneg n) _⟩, rfl⟩
  have hmean : ∫ T, F.1 T ∂μ = ((∫ T : TemperedField, clamp n (T f) ∂μ : ℝ) : ℂ) := integral_ofReal
  have hsame : ∫ T : TemperedField, clamp n (T g) ∂μ = ∫ T : TemperedField, clamp n (T f) ∂μ :=
    integral_map_field (continuous_pullField timeReflection) (heuc 1 timeReflection) (hclamp n f)
  have hpair : ∫ T, conj (F.1 (pullField timeReflection T)) * F.1 T ∂μ
      = ((∫ T : TemperedField, clamp n (T g) * clamp n (T f) ∂μ : ℝ) : ℂ) := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun T => ?_))
      (integral_ofReal (f := fun T : TemperedField => clamp n (T g) * clamp n (T f)))
    change conj ((clamp n (T g) : ℝ) : ℂ) * ((clamp n (T f) : ℝ) : ℂ) = _
    rw [Complex.conj_ofReal]
    exact (Complex.ofReal_mul _ _).symm
  refine ⟨F, fun h => ?_⟩
  rw [hpair, hmean, Complex.conj_ofReal, ← Complex.ofReal_mul] at h
  have h1 := Complex.ofReal_injective h
  rw [hsame] at hn
  exact absurd h1 hn.ne'

/-- Simple vacuum and gap at `t = 1`. -/
theorem exists_gap_one {Δ : ℝ} (hin : CriticalInputs Δ) (hlaw : LawConvergence)
    (hmom : MomentConvergence) (heuc : EuclideanInvariance) (hbounds : PairBounds) :
    ∃ m : ℝ, 0 < m ∧ HasMassGap (magneticLimit 1) m := by
  have h := isReflectionLaw_limit hin hlaw heuc 1
  obtain ⟨H, i₁, i₂, i₃, vec, T, ht⟩ := exists_time_evolution h
  obtain ⟨c, hc, hdecay⟩ := exists_matrix_decay hin hlaw heuc hbounds
  obtain ⟨F, hF⟩ := exists_correlated_cylinder hin hmom heuc hbounds
  obtain ⟨m, hcm, hvac, hgap⟩ := Semigroup.exists_gap (isSymmetricSemigroup ht)
    (exists_apply_ne_zero ht (exists_orthogonal_ne_zero ht hF))
    (centredVectors (magneticLimit 1 : Measure TemperedField) vec)
    (fun v hv => by
      obtain ⟨G, -, hG, rfl⟩ := hv
      rw [inner_vacuum ht, hG])
    (fun v hv => mem_closure_centred h ht hv) hc (fun v hv => by
      obtain ⟨G, hG, hG0, rfl⟩ := hv
      obtain ⟨C, hC⟩ := hdecay G hG hG0
      refine ⟨C, fun u hu => ?_⟩
      have hu0 : 0 ≤ u := by linarith
      rw [ht.shift u hu0 G (shiftCylinder u G) (shiftCylinder_apply hu0 G), ht.inner_vec]
      exact hC u hu)
  exact ⟨m, hc.trans_le hcm, H, i₁, i₂, i₃, vec, T, ht, hvac, hgap⟩

/-- **Simple vacuum and mass gap.**  For every `t ≠ 0` the time evolution of `Φ_t` has a simple
vacuum and the gap `|t| ^ (1 / y_h) m₁`. -/
theorem exists_mass_gap {Δ : ℝ} (hin : CriticalInputs Δ) (hlaw : LawConvergence)
    (hmom : MomentConvergence) (heuc : EuclideanInvariance) (hdil : Dilation Δ)
    (hrev : SpinReversal) (hbounds : PairBounds) :
    ∃ m₁ : ℝ, 0 < m₁ ∧ ∀ t : ℝ, t ≠ 0 →
      HasMassGap (magneticLimit t) (|t| ^ (1 / yh Δ) * m₁) := by
  obtain ⟨m₁, hm₁, hgap⟩ := exists_gap_one hin hlaw hmom heuc hbounds
  refine ⟨m₁, hm₁, fun t ht => ?_⟩
  have hy : 0 < yh Δ := by
    have := hin.limit.upper
    unfold yh
    linarith
  have habs : 0 < |t| := abs_pos.mpr ht
  set b : ℝ := |t| ^ (1 / yh Δ) with hb
  have hb0 : 0 < b := Real.rpow_pos_of_pos habs _
  have hpow : b ^ yh Δ = |t| := by
    rw [hb, ← Real.rpow_mul habs.le, one_div, inv_mul_cancel₀ hy.ne', Real.rpow_one]
  have h1 := hdil 1 b hb0
  rw [hpow, mul_one] at h1
  have h2 : HasMassGap (magneticLimit |t|) (b * m₁) :=
    hgap.dilate (Real.rpow_pos_of_pos hb0 _).ne' hb0 h1
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have h3 := hrev |t|
    rw [abs_of_neg hneg, neg_neg] at h3
    rw [abs_of_neg hneg] at h2
    exact h2.reverse h3
  · rwa [abs_of_pos hpos] at h2

end IsingMag

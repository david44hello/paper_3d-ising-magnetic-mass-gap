-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.MassGap
public import IsingMag.Lattice.RadialTest

/-!
# Decay of the covariances of the magnetic field at the rate of the mass gap

* `limitCov t f k`: the covariance of `Φ_t(f)` and `Φ_t(k)`.
* `limitCov_shift_le`: for a test `f` in the half space `x₁ > 0` the covariance of the reflected
  smear and the smear shifted by the time `u` is at most `E[Φ_t(f)²] exp (-m u)`.  The smear is not
  bounded, so the gap is applied to its truncations.
* `exists_limitCov_decay`: the covariance of a radial smear and its translate by `v` is at most a
  constant times `exp (-m |v|)`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace

namespace IsingMag

/-- The covariance of two smears in the limit law. -/
noncomputable def limitCov (t : ℝ) (f k : 𝓢(Space, ℝ)) : ℝ :=
  (∫ T : TemperedField, T f * T k ∂(magneticLimit t : Measure TemperedField))
    - (∫ T : TemperedField, T f ∂(magneticLimit t : Measure TemperedField))
      * ∫ T : TemperedField, T k ∂(magneticLimit t : Measure TemperedField)

/-! ### Moments -/

theorem integrable_smear (hmom : MomentConvergence) (t : ℝ) (k : 𝓢(Space, ℝ)) :
    Integrable (fun T : TemperedField => T k) (magneticLimit t : Measure TemperedField) := by
  have h := (hmom t 1 ![k]).1
  simpa only [Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero,
    Matrix.cons_val_fin_one] using h

theorem integrable_smear_mul (hmom : MomentConvergence) (t : ℝ) (f k : 𝓢(Space, ℝ)) :
    Integrable (fun T : TemperedField => T f * T k) (magneticLimit t : Measure TemperedField) := by
  have h := (hmom t 2 ![f, k]).1
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- Covariances on the lattice converge. -/
theorem tendsto_covar_smear (hmom : MomentConvergence) (t : ℝ) (f k : 𝓢(Space, ℝ)) :
    Tendsto (fun R => covar criticalCoupling (constField (t / criticalScale R))
        (fun σ => blockField (criticalScale R) R σ f)
        fun σ => blockField (criticalScale R) R σ k) atTop (𝓝 (limitCov t f k)) := by
  have h1 : ∀ k : 𝓢(Space, ℝ), Tendsto (fun R => smearExpect t R fun T => T k) atTop
      (𝓝 (∫ T : TemperedField, T k ∂(magneticLimit t : Measure TemperedField))) := fun k => by
    have h := (hmom t 1 ![k]).2 (fun _ => t) tendsto_const_nhds
    simp only [Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero,
      Matrix.cons_val_fin_one] at h
    exact h.congr fun R => integral_law_eq_smearExpect R t (continuous_eval k)
  have h2 : Tendsto (fun R => smearExpect t R fun T => T f * T k) atTop
      (𝓝 (∫ T : TemperedField, T f * T k ∂(magneticLimit t : Measure TemperedField))) := by
    have h := (hmom t 2 ![f, k]).2 (fun _ => t) tendsto_const_nhds
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact h.congr fun R =>
      integral_law_eq_smearExpect R t ((continuous_eval _).mul (continuous_eval _))
  refine (h2.sub ((h1 f).mul (h1 k))).congr fun R => ?_
  exact (covar_eq criticalCoupling _ ((continuous_eval _).comp (blockField_continuous _ _))
    ((continuous_eval _).comp (blockField_continuous _ _))).symm

/-! ### Invariance -/

theorem integral_smear_pull (heuc : EuclideanInvariance) (t : ℝ) (g : Space ≃ᵃⁱ[ℝ] Space)
    (f : 𝓢(Space, ℝ)) :
    ∫ T : TemperedField, T (pullTest g f) ∂(magneticLimit t : Measure TemperedField)
      = ∫ T : TemperedField, T f ∂(magneticLimit t : Measure TemperedField) :=
  integral_map_field (continuous_pullField g) (heuc t g) (continuous_eval f)

theorem integral_smear_mul_pull (heuc : EuclideanInvariance) (t : ℝ) (g : Space ≃ᵃⁱ[ℝ] Space)
    (f k : 𝓢(Space, ℝ)) :
    ∫ T : TemperedField, T (pullTest g f) * T (pullTest g k)
        ∂(magneticLimit t : Measure TemperedField)
      = ∫ T : TemperedField, T f * T k ∂(magneticLimit t : Measure TemperedField) :=
  integral_map_field (continuous_pullField g) (heuc t g) (G := fun T : TemperedField => T f * T k)
    ((continuous_eval f).mul (continuous_eval k))

theorem limitCov_pull (heuc : EuclideanInvariance) (t : ℝ) (g : Space ≃ᵃⁱ[ℝ] Space)
    (f k : 𝓢(Space, ℝ)) : limitCov t (pullTest g f) (pullTest g k) = limitCov t f k := by
  rw [limitCov, integral_smear_mul_pull heuc, integral_smear_pull heuc, integral_smear_pull heuc,
    limitCov]

/-! ### The gap -/

/-- The bound for unit vectors gives the bound for all vectors. -/
theorem norm_apply_le_of_isLUB {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : H →L[ℂ] H} {Ω : H} {a : ℝ}
    (h : IsLUB {r : ℝ | ∃ v, ⟪Ω, v⟫_ℂ = 0 ∧ ‖v‖ ≤ 1 ∧ r = ‖S v‖} a) {v : H}
    (hv : ⟪Ω, v⟫_ℂ = 0) : ‖S v‖ ≤ a * ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hne
  · simp
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hne
  have hscale : ‖((‖v‖⁻¹ : ℝ) : ℂ)‖ = ‖v‖⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  have h1 : ‖S (((‖v‖⁻¹ : ℝ) : ℂ) • v)‖ ≤ a := by
    refine h.1 ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_, rfl⟩
    · rw [inner_smul_right, hv, mul_zero]
    · rw [norm_smul, hscale, inv_mul_cancel₀ hpos.ne']
  rw [map_smul, norm_smul, hscale, inv_mul_le_iff₀ hpos] at h1
  linarith

/-- The truncation of a smear in the half space, as a cylinder. -/
noncomputable def clampCylinder (n : ℕ) {f : 𝓢(Space, ℝ)} (hf : HasCompactSupport f)
    (hf' : tsupport f ⊆ {x | 0 < x 0}) : halfSpaceCylinders :=
  ⟨fun T => ((clamp n (T f) : ℝ) : ℂ), 1, fun _ => f, fun y => ((clamp n (y 0) : ℝ) : ℂ),
    fun _ => hf, fun _ => hf',
    Complex.continuous_ofReal.comp ((continuous_clamp n).comp (continuous_apply 0)),
    ⟨n, fun y => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_clamp_le (Nat.cast_nonneg n) _⟩, rfl⟩

theorem continuous_clamp_eval (n : ℕ) (k : 𝓢(Space, ℝ)) :
    Continuous fun T : TemperedField => clamp n (T k) :=
  (continuous_clamp n).comp (continuous_eval k)

theorem memLp_clamp (n : ℕ) (k : 𝓢(Space, ℝ)) (μ : Measure TemperedField) [IsFiniteMeasure μ] :
    MemLp (fun T : TemperedField => clamp n (T k)) 2 μ :=
  MemLp.of_bound (continuous_clamp_eval n k).aestronglyMeasurable (n : ℝ)
    (Eventually.of_forall fun _ => abs_clamp_le (Nat.cast_nonneg n) _)

section Truncation

variable {t m : ℝ}

/-- The gap bound for the truncations. -/
theorem clamp_cov_le (hrefl : IsReflectionLaw (magneticLimit t : Measure TemperedField))
    (hmom : MomentConvergence) (heuc : EuclideanInvariance)
    (hgap : HasMassGap (magneticLimit t) m) {f : 𝓢(Space, ℝ)} (hf : HasCompactSupport f)
    (hf' : tsupport f ⊆ {x | 0 < x 0}) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    (∫ T : TemperedField, clamp n (T (pullTest timeReflection f))
        * clamp n (T (pullTest (timeShift u) f)) ∂(magneticLimit t : Measure TemperedField))
      - (∫ T : TemperedField, clamp n (T (pullTest timeReflection f))
          ∂(magneticLimit t : Measure TemperedField))
        * ∫ T : TemperedField, clamp n (T (pullTest (timeShift u) f))
          ∂(magneticLimit t : Measure TemperedField)
      ≤ Real.exp (-(m * u))
        * ∫ T : TemperedField, T f * T f ∂(magneticLimit t : Measure TemperedField) := by
  obtain ⟨H, i₁, i₂, i₃, vec, S, ht, -, hlub⟩ := hgap
  set μ : Measure TemperedField := (magneticLimit t : Measure TemperedField) with hμ
  set a : ℝ := ∫ T : TemperedField, clamp n (T f) ∂μ with ha
  have hmean : ∀ g : Space ≃ᵃⁱ[ℝ] Space,
      ∫ T : TemperedField, clamp n (T (pullTest g f)) ∂μ = a := fun g =>
    integral_map_field (continuous_pullField g) (heuc t g) (continuous_clamp_eval n f)
  let F := clampCylinder n hf hf'
  let W : halfSpaceCylinders := F - (a : ℂ) • oneCylinder
  have hW : ∀ T, W.1 T = ((clamp n (T f) - a : ℝ) : ℂ) := fun T => by
    change ((clamp n (T f) : ℝ) : ℂ) - (a : ℂ) * 1 = _
    rw [mul_one, Complex.ofReal_sub]
  have hint : Integrable (fun T : TemperedField => clamp n (T f)) μ :=
    (memLp_clamp n f μ).integrable one_le_two
  -- the centred truncation is orthogonal to the vacuum
  have horth : ⟪vec oneCylinder, vec W⟫_ℂ = 0 := by
    rw [inner_vacuum ht]
    simp only [hW]
    refine (integral_ofReal (f := fun T : TemperedField => clamp n (T f) - a)).trans ?_
    rw [integral_sub hint (integrable_const a), integral_const, probReal_univ, one_smul, ← ha,
      sub_self]
    exact Complex.ofReal_zero
  -- the matrix element is the covariance
  have hmatrix : ⟪vec W, S u (vec W)⟫_ℂ
      = (((∫ T : TemperedField, clamp n (T (pullTest timeReflection f))
          * clamp n (T (pullTest (timeShift u) f)) ∂μ) - a * a : ℝ) : ℂ) := by
    rw [ht.shift u hu W (shiftCylinder u W) (shiftCylinder_apply hu W), ht.inner_vec]
    have h1 := ProbabilityTheory.covariance_eq_sub (memLp_clamp n (pullTest timeReflection f) μ)
      (memLp_clamp n (pullTest (timeShift u) f) μ)
    rw [ProbabilityTheory.covariance, hmean, hmean] at h1
    refine Eq.trans ?_ (congrArg Complex.ofReal h1)
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun T => ?_))
      (integral_ofReal (f := fun T : TemperedField =>
        (clamp n (T (pullTest timeReflection f)) - a)
          * (clamp n (T (pullTest (timeShift u) f)) - a)))
    simp only [shiftCylinder_apply hu, hW, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul]
    rfl
  -- the norm is at most the second moment
  have hnorm : ‖vec W‖ ^ 2 ≤ ∫ T : TemperedField, T f * T f ∂μ := by
    refine (norm_vec_sq_le hrefl ht W).trans ?_
    have h1 : ∫ T, ‖W.1 T‖ ^ 2 ∂μ = ProbabilityTheory.variance (fun T => clamp n (T f)) μ := by
      rw [ProbabilityTheory.variance_eq_integral
        (continuous_clamp_eval n f).measurable.aemeasurable]
      refine integral_congr_ae (Eventually.of_forall fun T => ?_)
      simp only [hW]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h1]
    refine (ProbabilityTheory.variance_le_expectation_sq
      (continuous_clamp_eval n f).aestronglyMeasurable).trans ?_
    refine integral_mono ((memLp_clamp n f μ).integrable_sq) (integrable_smear_mul hmom t f f)
      fun T => ?_
    change clamp n (T f) ^ 2 ≤ T f * T f
    rw [← sq, ← sq_abs, ← sq_abs (T f)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_le_abs (Nat.cast_nonneg n) _) 2
  rw [hmean, hmean]
  have hexp := (Real.exp_pos (-(m * u))).le
  calc _ ≤ ‖⟪vec W, S u (vec W)⟫_ℂ‖ := by
        rw [hmatrix, Complex.norm_real]
        exact Real.le_norm_self _
    _ ≤ ‖vec W‖ * ‖S u (vec W)‖ := norm_inner_le_norm _ _
    _ ≤ ‖vec W‖ * (Real.exp (-(m * u)) * ‖vec W‖) :=
        mul_le_mul_of_nonneg_left (norm_apply_le_of_isLUB (hlub u hu) horth) (norm_nonneg _)
    _ = Real.exp (-(m * u)) * ‖vec W‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm hexp

/-- The gap bound for the covariance of a reflected and a shifted smear. -/
theorem limitCov_shift_le (hrefl : IsReflectionLaw (magneticLimit t : Measure TemperedField))
    (hmom : MomentConvergence) (heuc : EuclideanInvariance)
    (hgap : HasMassGap (magneticLimit t) m) {f : 𝓢(Space, ℝ)} (hf : HasCompactSupport f)
    (hf' : tsupport f ⊆ {x | 0 < x 0}) {u : ℝ} (hu : 0 ≤ u) :
    limitCov t (pullTest timeReflection f) (pullTest (timeShift u) f)
      ≤ Real.exp (-(m * u))
        * ∫ T : TemperedField, T f * T f ∂(magneticLimit t : Measure TemperedField) := by
  set μ : Measure TemperedField := (magneticLimit t : Measure TemperedField) with hμ
  have hlim1 : ∀ k : 𝓢(Space, ℝ), Tendsto (fun n : ℕ => ∫ T : TemperedField, clamp n (T k) ∂μ) atTop
      (𝓝 (∫ T : TemperedField, T k ∂μ)) := fun k =>
    tendsto_integral_of_dominated_convergence (fun T => |T k|)
      (fun n => (continuous_clamp_eval n k).aestronglyMeasurable) (integrable_smear hmom t k).abs
      (fun n => Eventually.of_forall fun T => abs_clamp_le_abs (Nat.cast_nonneg n) _)
      (Eventually.of_forall fun T => tendsto_clamp _)
  have hlim2 : ∀ k l : 𝓢(Space, ℝ), Tendsto (fun n : ℕ => ∫ T : TemperedField,
      clamp n (T k) * clamp n (T l) ∂μ) atTop (𝓝 (∫ T : TemperedField, T k * T l ∂μ)) :=
    fun k l => tendsto_integral_of_dominated_convergence (fun T => |T k * T l|)
      (fun n => ((continuous_clamp_eval n k).mul (continuous_clamp_eval n l)).aestronglyMeasurable)
      (integrable_smear_mul hmom t k l).abs
      (fun n => Eventually.of_forall fun T => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (abs_clamp_le_abs (Nat.cast_nonneg n) _)
          (abs_clamp_le_abs (Nat.cast_nonneg n) _) (abs_nonneg _) (abs_nonneg _))
      (Eventually.of_forall fun T => (tendsto_clamp _).mul (tendsto_clamp _))
  exact le_of_tendsto' ((hlim2 _ _).sub ((hlim1 _).mul (hlim1 _)))
    fun n => clamp_cov_le hrefl hmom heuc hgap hf hf' hu n

/-- **Decay at the rate of the gap in all directions.** -/
theorem exists_limitCov_decay (hrefl : IsReflectionLaw (magneticLimit t : Measure TemperedField))
    (hmom : MomentConvergence) (heuc : EuclideanInvariance) (hm : 0 < m)
    (hgap : HasMassGap (magneticLimit t) m) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Space,
      limitCov t radialTest (pullTest (translation v) radialTest) ≤ C * Real.exp (-(m * ‖v‖)) := by
  set S : ℝ := ∫ T : TemperedField, T radialTest * T radialTest
    ∂(magneticLimit t : Measure TemperedField) with hS
  have hS0 : 0 ≤ S := integral_nonneg fun T => mul_self_nonneg _
  refine ⟨Real.exp (6 * m) * (S + 1), by positivity, fun v => ?_⟩
  suffices h : limitCov t radialTest (pullTest (translation v) radialTest)
      ≤ Real.exp (-(m * (‖v‖ - 6))) * S by
    refine h.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (Real.exp_pos _).le).trans (le_of_eq ?_))
    have h1 : -(m * (‖v‖ - 6)) = 6 * m + -(m * ‖v‖) := by ring
    rw [h1, Real.exp_add]
    ring
  rcases le_or_gt 6 ‖v‖ with hv | hv
  · obtain ⟨g, hg1, hg2⟩ := exists_aligning_motion v
    rw [← limitCov_pull heuc t g, hg1, hg2]
    have h1 := limitCov_shift_le hrefl hmom heuc hgap hasCompactSupport_timeTest tsupport_timeTest
      (u := ‖v‖ - 6) (by linarith)
    rwa [timeTest, integral_smear_mul_pull heuc t (timeShift 3), ← hS, ← timeTest] at h1
  · -- bounded distances: Cauchy-Schwarz
    set f' := pullTest (translation v) radialTest with hf'
    have h1 : ∫ T : TemperedField, T f' * T f' ∂(magneticLimit t : Measure TemperedField) = S :=
      integral_smear_mul_pull heuc t (translation v) radialTest radialTest
    have h2 : ∫ T : TemperedField, T f' ∂(magneticLimit t : Measure TemperedField)
        = ∫ T : TemperedField, T radialTest ∂(magneticLimit t : Measure TemperedField) :=
      integral_smear_pull heuc t (translation v) radialTest
    have hi1 := integrable_smear_mul hmom t radialTest radialTest
    have hi2 := integrable_smear_mul hmom t f' f'
    have h3 : ∫ T : TemperedField, T radialTest * T f'
        ∂(magneticLimit t : Measure TemperedField) ≤ S := by
      calc _ ≤ ∫ T : TemperedField, (T radialTest * T radialTest + T f' * T f') / 2
            ∂(magneticLimit t : Measure TemperedField) := by
            refine integral_mono (integrable_smear_mul hmom t radialTest f')
              ((hi1.add hi2).div_const 2) fun T => ?_
            change T radialTest * T f' ≤ (T radialTest * T radialTest + T f' * T f') / 2
            nlinarith [sq_nonneg (T radialTest - T f')]
        _ = S := by
            rw [integral_div, integral_add hi1 hi2, h1, ← hS]
            ring
    have h4 : limitCov t radialTest f' ≤ S := by
      rw [limitCov, h2]
      nlinarith [mul_self_nonneg (∫ T : TemperedField, T radialTest
        ∂(magneticLimit t : Measure TemperedField))]
    refine h4.trans (le_mul_of_one_le_left hS0 (Real.one_le_exp ?_))
    nlinarith

end Truncation

end IsingMag

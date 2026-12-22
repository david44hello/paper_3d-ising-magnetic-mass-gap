-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Definitions
public import IsingMag.Lattice.LimitCovariance

/-!
# The covariance measure under rotations, and the sharp form of the gap bound

* `limitCov_eq_integral`: the covariance of two smears through the covariance measure.
* `IsCovarianceMeasure.map_isometry`: the image of a covariance measure under a linear isometry is a
  covariance measure.
* `limitCov_shift_le_self`: for a test `f` in the half space `x₁ > 0` the covariance of the
  reflected smear and the smear shifted by the time `u` is at most `exp (-m u)` times its value at
  `u = 0`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace

namespace IsingMag

variable {t : ℝ} {Γ : Measure Space}

/-! ### The covariance through the covariance measure -/

theorem memLp_smear (hmom : MomentConvergence) (t : ℝ) (k : 𝓢(Space, ℝ)) :
    MemLp (fun T : TemperedField => T k) 2 (magneticLimit t : Measure TemperedField) := by
  rw [memLp_two_iff_integrable_sq (continuous_eval k).aestronglyMeasurable]
  simpa only [sq] using integrable_smear_mul hmom t k k

theorem covariance_smear_eq (hmom : MomentConvergence) (t : ℝ) (f k : 𝓢(Space, ℝ)) :
    ProbabilityTheory.covariance (fun T : TemperedField => T f) (fun T => T k)
      (magneticLimit t : Measure TemperedField) = limitCov t f k := by
  rw [ProbabilityTheory.covariance_eq_sub (memLp_smear hmom t f) (memLp_smear hmom t k), limitCov]
  rfl

theorem limitCov_eq_integral (hmom : MomentConvergence)
    (hΓ : IsCovarianceMeasure (magneticLimit t) Γ) (f k : 𝓢(Space, ℝ)) :
    limitCov t f k = ∫ v : Space, (∫ u : Space, f u * k (u + v)) ∂Γ := by
  rw [← covariance_smear_eq hmom]
  exact hΓ.covariance f k

/-- The image of a covariance measure under a linear isometry is a covariance measure. -/
theorem IsCovarianceMeasure.map_isometry (hΓ : IsCovarianceMeasure (magneticLimit t) Γ)
    (hmom : MomentConvergence) (heuc : EuclideanInvariance) (L : Space ≃ₗᵢ[ℝ] Space) :
    IsCovarianceMeasure (magneticLimit t) (Γ.map L) := by
  have := hΓ.finite
  refine ⟨Measure.isFiniteMeasure_map _ _, fun f g => ?_⟩
  rw [covariance_smear_eq hmom, ← limitCov_pull heuc t L.toAffineIsometryEquiv f g,
    limitCov_eq_integral hmom hΓ]
  have h1 := L.toHomeomorph.measurableEmbedding.integral_map (μ := Γ)
    (fun v : Space => ∫ u : Space, f u * g (u + v))
  refine Eq.trans ?_ h1.symm
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have h2 := L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
    (fun u : Space => f u * g (u + L v))
  refine Eq.trans ?_ h2
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change f (L u) * g (L (u + v)) = f (L u) * g (L u + L v)
  rw [map_add]

/-! ### The sharp gap bound -/

variable {m : ℝ}

/-- The gap bound for the truncations, with the norm of the Hilbert space of time zero. -/
theorem clamp_cov_le_self (heuc : EuclideanInvariance)
    (hgap : HasMassGap (magneticLimit t) m) {f : 𝓢(Space, ℝ)} (hf : HasCompactSupport f)
    (hf' : tsupport f ⊆ {x | 0 < x 0}) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    (∫ T : TemperedField, clamp n (T (pullTest timeReflection f))
        * clamp n (T (pullTest (timeShift u) f)) ∂(magneticLimit t : Measure TemperedField))
      - (∫ T : TemperedField, clamp n (T f) ∂(magneticLimit t : Measure TemperedField))
        * ∫ T : TemperedField, clamp n (T f) ∂(magneticLimit t : Measure TemperedField)
      ≤ Real.exp (-(m * u))
        * ((∫ T : TemperedField, clamp n (T (pullTest timeReflection f)) * clamp n (T f)
            ∂(magneticLimit t : Measure TemperedField))
          - (∫ T : TemperedField, clamp n (T f) ∂(magneticLimit t : Measure TemperedField))
            * ∫ T : TemperedField, clamp n (T f) ∂(magneticLimit t : Measure TemperedField)) := by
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
  have horth : ⟪vec oneCylinder, vec W⟫_ℂ = 0 := by
    rw [inner_vacuum ht]
    simp only [hW]
    refine (integral_ofReal (f := fun T : TemperedField => clamp n (T f) - a)).trans ?_
    rw [integral_sub hint (integrable_const a), integral_const, probReal_univ, one_smul, ← ha,
      sub_self]
    exact Complex.ofReal_zero
  have hmatrix : ∀ w : ℝ, 0 ≤ w → ⟪vec W, S w (vec W)⟫_ℂ
      = (((∫ T : TemperedField, clamp n (T (pullTest timeReflection f))
          * clamp n (T (pullTest (timeShift w) f)) ∂μ) - a * a : ℝ) : ℂ) := fun w hw => by
    rw [ht.shift w hw W (shiftCylinder w W) (shiftCylinder_apply hw W), ht.inner_vec]
    have h1 := ProbabilityTheory.covariance_eq_sub (memLp_clamp n (pullTest timeReflection f) μ)
      (memLp_clamp n (pullTest (timeShift w) f) μ)
    rw [ProbabilityTheory.covariance, hmean, hmean] at h1
    refine Eq.trans ?_ (congrArg Complex.ofReal h1)
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun T => ?_))
      (integral_ofReal (f := fun T : TemperedField =>
        (clamp n (T (pullTest timeReflection f)) - a)
          * (clamp n (T (pullTest (timeShift w) f)) - a)))
    simp only [shiftCylinder_apply hw, hW, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul]
    rfl
  have hzero : pullTest (timeShift 0) f = f := by
    ext x
    rw [pullTest_apply, shift_zero]
  have hnorm : ‖vec W‖ ^ 2 = (∫ T : TemperedField, clamp n (T (pullTest timeReflection f))
      * clamp n (T f) ∂μ) - a * a := by
    have h1 := hmatrix 0 le_rfl
    rw [ht.shift 0 le_rfl W W (fun ω => by rw [pullField_shift_zero]), hzero,
      inner_self_eq_norm_sq_to_K] at h1
    have h2 : ((‖vec W‖ ^ 2 : ℝ) : ℂ) = (((∫ T : TemperedField,
        clamp n (T (pullTest timeReflection f)) * clamp n (T f) ∂μ) - a * a : ℝ) : ℂ) := by
      rw [← h1, Complex.ofReal_pow]
      rfl
    exact Complex.ofReal_injective h2
  rw [← hnorm]
  calc _ ≤ ‖⟪vec W, S u (vec W)⟫_ℂ‖ := by
        rw [hmatrix u hu, Complex.norm_real]
        exact Real.le_norm_self _
    _ ≤ ‖vec W‖ * ‖S u (vec W)‖ := norm_inner_le_norm _ _
    _ ≤ ‖vec W‖ * (Real.exp (-(m * u)) * ‖vec W‖) :=
        mul_le_mul_of_nonneg_left (norm_apply_le_of_isLUB (hlub u hu) horth) (norm_nonneg _)
    _ = Real.exp (-(m * u)) * ‖vec W‖ ^ 2 := by ring

/-- **The sharp gap bound** for the covariance of a reflected and a shifted smear. -/
theorem limitCov_shift_le_self (hmom : MomentConvergence) (heuc : EuclideanInvariance)
    (hgap : HasMassGap (magneticLimit t) m) {f : 𝓢(Space, ℝ)} (hf : HasCompactSupport f)
    (hf' : tsupport f ⊆ {x | 0 < x 0}) {u : ℝ} (hu : 0 ≤ u) :
    limitCov t (pullTest timeReflection f) (pullTest (timeShift u) f)
      ≤ Real.exp (-(m * u)) * limitCov t (pullTest timeReflection f) f := by
  rw [limitCov, limitCov, integral_smear_pull heuc, integral_smear_pull heuc]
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
  exact le_of_tendsto_of_tendsto' ((hlim2 _ _).sub ((hlim1 _).mul (hlim1 _)))
    (((hlim2 _ _).sub ((hlim1 _).mul (hlim1 _))).const_mul _)
    fun n => clamp_cov_le_self heuc hgap hf hf' hu n

end IsingMag

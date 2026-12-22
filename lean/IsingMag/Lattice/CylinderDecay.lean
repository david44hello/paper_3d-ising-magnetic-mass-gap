-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.SmearCovariance
public import IsingMag.Lattice.FieldHilbert
public import IsingMag.Lattice.LipschitzApprox

/-!
# Lipschitz cylinders: decay in time and density

* `exists_matrix_decay`: for a centred Lipschitz cylinder `F` the matrix element of `F` and its
  translate by the time `u ≥ 1` is at most a constant times `exp (-c u)` (5.5), with a rate `c` that
  does not depend on `F`.
* `mem_closure_centred`: the vectors of centred Lipschitz cylinders are dense in the orthogonal
  complement of the vacuum.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace NNReal

namespace IsingMag

/-- A bounded Lipschitz function of finitely many smears with smooth compact tests in the half
space. -/
def IsLipschitzCylinder (F : TemperedField → ℂ) : Prop :=
  ∃ (n : ℕ) (f : Fin n → 𝓢(Space, ℝ)) (φ : (Fin n → ℝ) → ℂ) (K : ℝ≥0),
    (∀ i, HasCompactSupport (f i)) ∧ (∀ i, tsupport (f i) ⊆ {x | 0 < x 0}) ∧
      LipschitzWith K φ ∧ (∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C) ∧ F = fun T => φ fun i => T (f i)

/-! ### Decay -/

theorem continuous_smears {n : ℕ} (f : Fin n → 𝓢(Space, ℝ)) :
    Continuous fun (T : TemperedField) i => T (f i) := continuous_pi fun i => continuous_eval (f i)

/-- Decay of the covariances of real Lipschitz cylinders in the limit law. -/
theorem exists_limit_decay {Δ : ℝ} (hin : CriticalInputs Δ) (hlaw : LawConvergence)
    (hbounds : PairBounds) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (f : Fin n → 𝓢(Space, ℝ)), (∀ i, HasCompactSupport (f i)) →
      (∀ i, tsupport (f i) ⊆ {x | 0 < x 0}) → ∀ (φ ψ : (Fin n → ℝ) → ℝ) (K K' : ℝ≥0),
      LipschitzWith K φ → LipschitzWith K' ψ → ∀ B : ℝ, (∀ y, |φ y| ≤ B) → (∀ y, |ψ y| ≤ B) →
      ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
        |(∫ T, φ (fun i => T (pullTest timeReflection (f i)))
              * ψ (fun i => T (pullTest (timeShift u) (f i)))
              ∂(magneticLimit 1 : Measure TemperedField))
            - (∫ T, φ (fun i => T (pullTest timeReflection (f i)))
              ∂(magneticLimit 1 : Measure TemperedField))
              * ∫ T, ψ (fun i => T (pullTest (timeShift u) (f i)))
                ∂(magneticLimit 1 : Measure TemperedField)|
          ≤ C * Real.exp (-(c * u)) := by
  obtain ⟨c, hc, h⟩ := exists_smear_decay hin hbounds
  refine ⟨c, hc, fun {n} f hf hf' φ ψ K K' hφ hψ B hB hB' => ?_⟩
  obtain ⟨C, hC⟩ := h f f hf hf' hf hf' φ ψ K K' hφ hψ
  refine ⟨C, fun u hu => ?_⟩
  have hφc : Continuous fun T : TemperedField => φ fun i => T (pullTest timeReflection (f i)) :=
    hφ.continuous.comp (continuous_smears _)
  have hψc : Continuous fun T : TemperedField => ψ fun i => T (pullTest (timeShift u) (f i)) :=
    hψ.continuous.comp (continuous_smears _)
  have h1 := tendsto_integral_law hlaw 1
    (G := fun T => φ (fun i => T (pullTest timeReflection (f i)))
      * ψ fun i => T (pullTest (timeShift u) (f i))) (hφc.mul hψc) (C := B * B) fun T => by
      rw [abs_mul]
      exact mul_le_mul (hB _) (hB' _) (abs_nonneg _) ((abs_nonneg _).trans (hB fun _ => 0))
  have h2 := tendsto_integral_law hlaw 1 hφc fun T => hB _
  have h3 := tendsto_integral_law hlaw 1 hψc fun T => hB' _
  refine le_of_tendsto (h1.sub (h2.mul h3)).abs ((hC u hu).mono fun R hR => ?_)
  refine (le_of_eq (congrArg abs ?_)).trans hR
  exact (covar_eq criticalCoupling _ (hφc.comp (blockField_continuous _ _))
    (hψc.comp (blockField_continuous _ _))).symm

/-- (5.5): decay of the matrix elements of centred Lipschitz cylinders. -/
theorem exists_matrix_decay {Δ : ℝ} (hin : CriticalInputs Δ) (hlaw : LawConvergence)
    (heuc : EuclideanInvariance) (hbounds : PairBounds) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : halfSpaceCylinders, IsLipschitzCylinder F.1 →
      ∫ T, F.1 T ∂(magneticLimit 1 : Measure TemperedField) = 0 →
      ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
        ‖fieldForm (magneticLimit 1) F (shiftCylinder u F)‖ ≤ C * Real.exp (-(c * u)) := by
  obtain ⟨c, hc, h⟩ := exists_limit_decay hin hlaw hbounds
  refine ⟨c, hc, fun F hF hmean => ?_⟩
  obtain ⟨n, f, φ, K, hf, hf', hφ, ⟨B, hB⟩, hFφ⟩ := hF
  have hre : LipschitzWith (‖Complex.reCLM‖₊ * K) fun y => (φ y).re :=
    Complex.reCLM.lipschitz.comp hφ
  have him : LipschitzWith (‖Complex.imCLM‖₊ * K) fun y => (φ y).im :=
    Complex.imCLM.lipschitz.comp hφ
  have hreB : ∀ y, |(φ y).re| ≤ B := fun y => (Complex.abs_re_le_norm _).trans (hB y)
  have himB : ∀ y, |(φ y).im| ≤ B := fun y => (Complex.abs_im_le_norm _).trans (hB y)
  obtain ⟨C₁, h₁⟩ := h f hf hf' _ _ _ _ hre hre B hreB hreB
  obtain ⟨C₂, h₂⟩ := h f hf hf' _ _ _ _ him him B himB himB
  obtain ⟨C₃, h₃⟩ := h f hf hf' _ _ _ _ hre him B hreB himB
  obtain ⟨C₄, h₄⟩ := h f hf hf' _ _ _ _ him hre B himB hreB
  refine ⟨C₁ + C₂ + (C₃ + C₄), fun u hu => ?_⟩
  have hu0 : 0 ≤ u := by linarith
  set μ : Measure TemperedField := (magneticLimit 1 : Measure TemperedField) with hμ
  set X : TemperedField → Fin n → ℝ := fun T i => T (pullTest timeReflection (f i)) with hX
  set Y : TemperedField → Fin n → ℝ := fun T i => T (pullTest (timeShift u) (f i)) with hY
  have hXc : Continuous X := continuous_smears _
  have hYc : Continuous Y := continuous_smears _
  -- the means vanish
  have hFint : Integrable F.1 μ := by
    obtain ⟨D, hD⟩ := (cylinder_mem F).exists_bound
    exact integrable_field (cylinder_mem F).continuous hD μ
  have hmeanY : ∫ T, φ (Y T) ∂μ = 0 := by
    rw [← hmean, ← integral_map_field (continuous_pullField (timeShift u)) (heuc 1 (timeShift u))
      (cylinder_mem F).continuous, hFφ]
    rfl
  have hYint : Integrable (fun T => φ (Y T)) μ :=
    integrable_field (hφ.continuous.comp hYc) (fun T => hB _) μ
  have hmeanRe : ∫ T, (φ (Y T)).re ∂μ = 0 := by
    have h1 := Complex.reCLM.integral_comp_comm hYint
    rw [hmeanY] at h1
    simpa using h1
  have hmeanIm : ∫ T, (φ (Y T)).im ∂μ = 0 := by
    have h1 := Complex.imCLM.integral_comp_comm hYint
    rw [hmeanY] at h1
    simpa using h1
  have k₁ := h₁ u hu
  have k₂ := h₂ u hu
  have k₃ := h₃ u hu
  have k₄ := h₄ u hu
  change |(∫ T, (φ (X T)).re * (φ (Y T)).re ∂μ) - (∫ T, (φ (X T)).re ∂μ) * ∫ T, (φ (Y T)).re ∂μ|
    ≤ _ at k₁
  change |(∫ T, (φ (X T)).im * (φ (Y T)).im ∂μ) - (∫ T, (φ (X T)).im ∂μ) * ∫ T, (φ (Y T)).im ∂μ|
    ≤ _ at k₂
  change |(∫ T, (φ (X T)).re * (φ (Y T)).im ∂μ) - (∫ T, (φ (X T)).re ∂μ) * ∫ T, (φ (Y T)).im ∂μ|
    ≤ _ at k₃
  change |(∫ T, (φ (X T)).im * (φ (Y T)).re ∂μ) - (∫ T, (φ (X T)).im ∂μ) * ∫ T, (φ (Y T)).re ∂μ|
    ≤ _ at k₄
  rw [hmeanRe, mul_zero, sub_zero] at k₁ k₄
  rw [hmeanIm, mul_zero, sub_zero] at k₂ k₃
  -- products of bounded continuous functions are integrable
  have hprod : ∀ p q : ℂ → ℝ, Continuous p → Continuous q → (∀ z, |p z| ≤ ‖z‖) →
      (∀ z, |q z| ≤ ‖z‖) → Integrable (fun T => p (φ (X T)) * q (φ (Y T))) μ :=
    fun p q hp hq hp' hq' => integrable_field
      ((hp.comp (hφ.continuous.comp hXc)).mul (hq.comp (hφ.continuous.comp hYc)))
      (C := B * B) (fun T => by
        change ‖p (φ (X T)) * q (φ (Y T))‖ ≤ B * B
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hp' _).trans (hB _)) ((hq' _).trans (hB _)) (abs_nonneg _)
          ((norm_nonneg _).trans (hB fun _ => 0))) μ
  have hform : fieldForm μ F (shiftCylinder u F) = ∫ T, conj (φ (X T)) * φ (Y T) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun T => ?_)
    simp only [shiftCylinder_apply hu0, hFφ]
    rfl
  have hint : Integrable (fun T => conj (φ (X T)) * φ (Y T)) μ :=
    integrable_field ((Complex.continuous_conj.comp (hφ.continuous.comp hXc)).mul
      (hφ.continuous.comp hYc)) (C := B * B) (fun T => by
        change ‖conj (φ (X T)) * φ (Y T)‖ ≤ B * B
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (hB _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hB fun _ => 0))) μ
  have hrePart : (∫ T, conj (φ (X T)) * φ (Y T) ∂μ).re
      = (∫ T, (φ (X T)).re * (φ (Y T)).re ∂μ) + ∫ T, (φ (X T)).im * (φ (Y T)).im ∂μ := by
    rw [← integral_add (hprod _ _ Complex.continuous_re Complex.continuous_re
      Complex.abs_re_le_norm Complex.abs_re_le_norm) (hprod _ _ Complex.continuous_im
      Complex.continuous_im Complex.abs_im_le_norm Complex.abs_im_le_norm)]
    refine (Complex.reCLM.integral_comp_comm hint).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun T => ?_)
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have himPart : (∫ T, conj (φ (X T)) * φ (Y T) ∂μ).im
      = (∫ T, (φ (X T)).re * (φ (Y T)).im ∂μ) - ∫ T, (φ (X T)).im * (φ (Y T)).re ∂μ := by
    rw [← integral_sub (hprod _ _ Complex.continuous_re Complex.continuous_im
      Complex.abs_re_le_norm Complex.abs_im_le_norm) (hprod _ _ Complex.continuous_im
      Complex.continuous_re Complex.abs_im_le_norm Complex.abs_re_le_norm)]
    refine (Complex.imCLM.integral_comp_comm hint).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun T => ?_)
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hform]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [hrePart, himPart]
  calc _ ≤ (C₁ * Real.exp (-(c * u)) + C₂ * Real.exp (-(c * u)))
        + (C₃ * Real.exp (-(c * u)) + C₄ * Real.exp (-(c * u))) :=
        add_le_add ((abs_add_le _ _).trans (add_le_add k₁ k₂))
          ((abs_sub _ _).trans (add_le_add k₃ k₄))
    _ = (C₁ + C₂ + (C₃ + C₄)) * Real.exp (-(c * u)) := by ring

/-! ### Density -/

/-- The complex lower envelope. -/
noncomputable def complexEnvelope {α : Type*} [PseudoMetricSpace α] (φ : α → ℂ) (k : ℕ) (y : α) :
    ℂ := ⟨lowerEnvelope (fun z => (φ z).re) k y, lowerEnvelope (fun z => (φ z).im) k y⟩

section Envelope

variable {α : Type*} [PseudoMetricSpace α] {φ : α → ℂ} {C : ℝ}

theorem norm_complexEnvelope_le (hC : ∀ z, ‖φ z‖ ≤ C) (k : ℕ) (y : α) :
    ‖complexEnvelope φ k y‖ ≤ C + C :=
  (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
    (abs_lowerEnvelope_le (fun z => (Complex.abs_re_le_norm _).trans (hC z)) k y)
    (abs_lowerEnvelope_le (fun z => (Complex.abs_im_le_norm _).trans (hC z)) k y))

theorem lipschitz_complexEnvelope (hC : ∀ z, ‖φ z‖ ≤ C) (k : ℕ) :
    LipschitzWith (k + k) (complexEnvelope φ k) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 := (lipschitz_lowerEnvelope
    (fun z => (Complex.abs_re_le_norm _).trans (hC z)) k).dist_le_mul x y
  have h2 := (lipschitz_lowerEnvelope
    (fun z => (Complex.abs_im_le_norm _).trans (hC z)) k).dist_le_mul x y
  rw [Real.dist_eq] at h1 h2
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  push_cast
  ring

theorem tendsto_complexEnvelope (hC : ∀ z, ‖φ z‖ ≤ C) (hφ : Continuous φ) (y : α) :
    Tendsto (fun k => ‖φ y - complexEnvelope φ k y‖) atTop (𝓝 0) := by
  have h1 := tendsto_lowerEnvelope (fun z => (Complex.abs_re_le_norm _).trans (hC z))
    (Complex.continuous_re.comp hφ).continuousAt (y := y)
  have h2 := tendsto_lowerEnvelope (fun z => (Complex.abs_im_le_norm _).trans (hC z))
    (Complex.continuous_im.comp hφ).continuousAt (y := y)
  have h3 := (h1.const_sub (φ y).re).abs.add (h2.const_sub (φ y).im).abs
  simp only [Function.comp_apply, sub_self, abs_zero, add_zero] at h3
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => Complex.norm_le_abs_re_add_abs_im _) h3

end Envelope

/-- Every cylinder is a limit in `L²` of Lipschitz cylinders. -/
theorem exists_lipschitz_approx (μ : Measure TemperedField) [IsProbabilityMeasure μ]
    (F : halfSpaceCylinders) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : halfSpaceCylinders, IsLipschitzCylinder G.1 ∧ ∫ T, ‖(F - G).1 T‖ ^ 2 ∂μ < ε := by
  obtain ⟨n, f, φ, hf, hf', hφ, ⟨C, hC⟩, hFφ⟩ := cylinder_mem F
  have hcont : ∀ k, Continuous (complexEnvelope φ k) := fun k =>
    (lipschitz_complexEnvelope hC k).continuous
  let G : ℕ → halfSpaceCylinders := fun k =>
    ⟨fun T => complexEnvelope φ k fun i => T (f i), n, f, complexEnvelope φ k, hf, hf', hcont k,
      ⟨C + C, norm_complexEnvelope_le hC k⟩, rfl⟩
  have hG : ∀ k, IsLipschitzCylinder (G k).1 := fun k =>
    ⟨n, f, complexEnvelope φ k, _, hf, hf', lipschitz_complexEnvelope hC k,
      ⟨C + C, norm_complexEnvelope_le hC k⟩, rfl⟩
  have hval : ∀ k T, (F - G k).1 T = φ (fun i => T (f i)) - complexEnvelope φ k fun i => T (f i) :=
    fun k T => by
      change F.1 T - (G k).1 T = _
      rw [hFφ]
  have hlim : Tendsto (fun k => ∫ T, ‖(F - G k).1 T‖ ^ 2 ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (C + (C + C)) ^ 2) (fun k => ?_)
      (integrable_const _) (fun k => Eventually.of_forall fun T => ?_)
      (Eventually.of_forall fun T => ?_)
    · exact ((cylinder_mem (F - G k)).continuous.norm.pow 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hval]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (hC _) (norm_complexEnvelope_le hC k _))) 2
    · simp only [hval]
      simpa using (tendsto_complexEnvelope hC hφ fun i => T (f i)).pow 2
  rw [integral_zero] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const hε).exists
  exact ⟨G k, hG k, hk⟩

/-- The vectors of centred Lipschitz cylinders. -/
def centredVectors (μ : Measure TemperedField) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (vec : halfSpaceCylinders →ₗ[ℂ] H) : Set H :=
  {v | ∃ F : halfSpaceCylinders, IsLipschitzCylinder F.1 ∧ ∫ T, F.1 T ∂μ = 0 ∧ v = vec F}

variable {μ : Measure TemperedField} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {vec : halfSpaceCylinders →ₗ[ℂ] H} {T : ℝ → H →L[ℂ] H}

/-- The vectors of centred Lipschitz cylinders are dense in the complement of the vacuum. -/
theorem mem_closure_centred (h : IsReflectionLaw μ) (ht : IsTimeEvolution μ vec T) {v : H}
    (hv : ⟪vec oneCylinder, v⟫_ℂ = 0) : v ∈ closure (centredVectors μ vec) := by
  have := h.prob
  have hone : ‖vec oneCylinder‖ = 1 := (isSymmetricSemigroup ht).norm_vacuum
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨F, hF⟩ := ht.dense.exists_dist_lt v (show 0 < ε / 4 by positivity)
  obtain ⟨G, hG, hFG⟩ := exists_lipschitz_approx μ F (show 0 < (ε / 4) ^ 2 by positivity)
  have h1 : ‖vec F - vec G‖ < ε / 4 := by
    rw [← map_sub]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) ((norm_vec_sq_le h ht (F - G)).trans_lt hFG)
  have h2 : ‖v - vec G‖ < ε / 2 := by
    rw [dist_eq_norm] at hF
    calc ‖v - vec G‖ = ‖(v - vec F) + (vec F - vec G)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖v - vec F‖ + ‖vec F - vec G‖ := norm_add_le _ _
      _ < ε / 2 := by linarith
  set a : ℂ := ∫ T, G.1 T ∂μ with ha
  have h3 : ‖a‖ ≤ ‖v - vec G‖ := by
    have h4 : ⟪vec oneCylinder, vec G - v⟫_ℂ = a := by
      rw [inner_sub_right, hv, sub_zero, inner_vacuum ht]
    rw [← h4, norm_sub_rev v]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hone, one_mul]
  have hGint : Integrable G.1 μ := by
    obtain ⟨D, hD⟩ := (cylinder_mem G).exists_bound
    exact integrable_field (cylinder_mem G).continuous hD μ
  refine ⟨vec (G - a • oneCylinder), ⟨G - a • oneCylinder, ?_, ?_, rfl⟩, ?_⟩
  · obtain ⟨n, f, φ, K, hf, hf', hφ, ⟨C, hC⟩, hGφ⟩ := hG
    refine ⟨n, f, fun y => φ y - a, K, hf, hf', LipschitzWith.of_dist_le_mul fun x y => ?_,
      ⟨C + ‖a‖, fun y => (norm_sub_le _ _).trans (add_le_add (hC y) le_rfl)⟩, ?_⟩
    · rw [dist_sub_right]
      exact hφ.dist_le_mul x y
    · funext T
      change G.1 T - a * 1 = _
      rw [mul_one, hGφ]
  · have h5 : ∀ T, (G - a • oneCylinder).1 T = G.1 T - a := fun T => by
      change G.1 T - a * 1 = _
      rw [mul_one]
    simp only [h5]
    rw [integral_sub hGint (integrable_const a)]
    simp [ha]
  · rw [map_sub, map_smul, dist_eq_norm]
    calc ‖v - (vec G - a • vec oneCylinder)‖ = ‖(v - vec G) + a • vec oneCylinder‖ := by
          congr 1; abel
      _ ≤ ‖v - vec G‖ + ‖a • vec oneCylinder‖ := norm_add_le _ _
      _ < ε := by rw [norm_smul, hone, mul_one]; linarith

end IsingMag

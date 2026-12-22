-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Riemann

/-!
# The two predicates on the zero-field model can hold together

`ZeroFieldMoments` and `PlusBoundaryBound` are predicates of correlations and plus means.  They are
satisfied together by the explicit numbers below, with spin dimension `Δ = 5 / 8`: the pair function
is the integral of `|x - y|^(-2 Δ)` over two unit cells of the lattice, and all other correlations of
a positive number of spins are set to zero.  So the normalization by `s_R`, the exponent `-2 Δ`, the
positive constant and the convergence of all moments fit together.

These numbers are not the correlations of a spin model, and the plus means are chosen so that the
second predicate holds with constant one.  Nothing is claimed here about the critical model.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag.InputsExample

/-- The kernel `|x - y|^(-5/4)`. -/
noncomputable def kernel (p : Space × Space) : ℝ := ‖p.1 - p.2‖ ^ (-(2 * (5 / 8 : ℝ)))

/-- The pair function: the integral of the kernel over two unit cells. -/
noncomputable def cellPair (z w : Site) : ℝ :=
  ∫ p in {p : Space × Space | (cellOf p.1, cellOf p.2) = (z, w)}, kernel p

/-- Correlations with this pair function. -/
noncomputable def corr : (k : ℕ) → (Fin k → Site) → ℝ
  | 0, _ => 1
  | 2, z => cellPair (z 0) (z 1)
  | _, _ => 0

theorem kernel_nonneg (p : Space × Space) : 0 ≤ kernel p := Real.rpow_nonneg (norm_nonneg _) _

theorem kernel_measurable : Measurable kernel := by unfold kernel; fun_prop

/-- The part of the kernel near the diagonal is integrable in three dimensions. -/
theorem near_integrable :
    Integrable (fun x : Space => (Iio (1 : ℝ)).indicator (fun r => r ^ (-(5 / 4 : ℝ))) ‖x‖) := by
  rw [integrable_fun_norm_addHaar (volume : Measure Space)]
  have hdim : Module.finrank ℝ Space - 1 = 2 := by simp
  rw [hdim]
  have h1 : IntegrableOn (fun r : ℝ => r ^ (3 / 4 : ℝ)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by norm_num)
  have h2 : IntegrableOn ((Iio (1 : ℝ)).indicator fun r => r ^ (3 / 4 : ℝ)) (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio]
    exact h1.mono_set fun r hr => ⟨hr.2, hr.1⟩
  refine h2.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hr0 : (0 : ℝ) < r := hr
  by_cases h : r ∈ Iio (1 : ℝ)
  · simp only [indicator_of_mem h, smul_eq_mul]
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr0]
    norm_num
  · simp [indicator_of_notMem h]

/-- The function that dominates all integrands below. -/
noncomputable def dominant (p : Space × Space) : ℝ := decay p.1 * decay p.2 * kernel p

theorem dominant_integrable : Integrable dominant := by
  have hfar : Integrable (fun p : Space × Space => decay p.1 * decay p.2) :=
    decay_integrable.mul_prod decay_integrable
  have hnear : Integrable (fun p : Space × Space =>
      decay p.2 * (Iio (1 : ℝ)).indicator (fun r => r ^ (-(5 / 4 : ℝ))) ‖p.1 - p.2‖) :=
    decay_integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) near_integrable
  refine (hfar.add hnear).mono' ?_ (Eventually.of_forall fun p => ?_)
  · have : Measurable dominant := by unfold dominant decay kernel; fun_prop
    exact this.aestronglyMeasurable
  · have h1 := (decay_pos p.1).le
    have h2 := (decay_pos p.2).le
    have hk := kernel_nonneg p
    rw [show dominant p = decay p.1 * decay p.2 * kernel p from rfl,
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg h1 h2) hk)]
    simp only [Pi.add_apply]
    have hexp : -(2 * (5 / 8 : ℝ)) = -(5 / 4 : ℝ) := by norm_num
    by_cases h : ‖p.1 - p.2‖ < 1
    · rw [indicator_of_mem (show ‖p.1 - p.2‖ ∈ Iio (1 : ℝ) from h)]
      have : dominant p ≤ decay p.2 * ‖p.1 - p.2‖ ^ (-(5 / 4 : ℝ)) := by
        rw [dominant, kernel, hexp]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
        exact mul_le_of_le_one_left h2 (decay_le_one _)
      change dominant p ≤ _
      nlinarith [mul_nonneg h1 h2]
    · rw [indicator_of_notMem (show ‖p.1 - p.2‖ ∉ Iio (1 : ℝ) from h)]
      have hle : kernel p ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (not_lt.mp h) (by norm_num)
      rw [mul_zero, add_zero]
      exact mul_le_of_le_one_right (mul_nonneg h1 h2) hle

/-- The integrand of the smeared pair, on the lattice of mesh `1 / R`. -/
noncomputable def steps (f g : Space → ℝ) (R : ℝ) (p : Space × Space) : ℝ :=
  f (rounded R p.1) * g (rounded R p.2) * kernel p

theorem steps_measurable {f g : Space → ℝ} (hf : Test f) (hg : Test g) (R : ℝ) :
    Measurable (steps f g R) :=
  ((hf.cont.measurable.comp ((rounded_measurable R).comp measurable_fst)).mul
    (hg.cont.measurable.comp ((rounded_measurable R).comp measurable_snd))).mul kernel_measurable

theorem exists_steps_bound {f g : Space → ℝ} (hf : Test f) (hg : Test g) :
    ∃ C, ∀ R, 1 ≤ R → ∀ p, ‖steps f g R p‖ ≤ C * dominant p := by
  obtain ⟨Cf, hCf⟩ := hf.bound
  obtain ⟨Cg, hCg⟩ := hg.bound
  have hpos : ∀ {F : Space → ℝ} {C : ℝ}, (∀ x, |F x| ≤ C * decay x) → 0 ≤ C := fun {F C} h => by
    have := (abs_nonneg _).trans (h 0)
    exact nonneg_of_mul_nonneg_left this (decay_pos 0)
  have hone : ∀ {F : Space → ℝ} {C : ℝ}, (∀ x, |F x| ≤ C * decay x) → ∀ R, 1 ≤ R → ∀ x,
      |F (rounded R x)| ≤ C * 81 * decay x := fun {F C} h R hR x => by
    refine (h _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (decay_rounded_le hR x) (hpos h)
  refine ⟨Cf * 81 * (Cg * 81), fun R hR p => ?_⟩
  rw [steps, norm_mul, norm_mul, Real.norm_of_nonneg (kernel_nonneg p), Real.norm_eq_abs,
    Real.norm_eq_abs]
  calc |f (rounded R p.1)| * |g (rounded R p.2)| * kernel p
      ≤ Cf * 81 * decay p.1 * (Cg * 81 * decay p.2) * kernel p := by
        refine mul_le_mul_of_nonneg_right ?_ (kernel_nonneg p)
        have h81 : 0 ≤ Cf * 81 * decay p.1 :=
          mul_nonneg (mul_nonneg (hpos hCf) (by norm_num)) (decay_pos _).le
        exact mul_le_mul (hone hCf R hR _) (hone hCg R hR _) (abs_nonneg _) h81
    _ = Cf * 81 * (Cg * 81) * dominant p := by rw [dominant]; ring

theorem steps_integrable {f g : Space → ℝ} (hf : Test f) (hg : Test g) {R : ℝ} (hR : 1 ≤ R) :
    Integrable (steps f g R) := by
  obtain ⟨C, hC⟩ := exists_steps_bound hf hg
  exact (dominant_integrable.const_mul C).mono' (steps_measurable hf hg R).aestronglyMeasurable
    (Eventually.of_forall (hC R hR))

theorem tendsto_steps {f g : Space → ℝ} (hf : Test f) (hg : Test g) :
    Tendsto (fun R => ∫ p, steps f g R p) atTop (𝓝 (∫ p : Space × Space, f p.1 * g p.2 * kernel p)) := by
  obtain ⟨C, hC⟩ := exists_steps_bound hf hg
  refine tendsto_integral_filter_of_dominated_convergence (fun p => C * dominant p)
    (Eventually.of_forall fun R => (steps_measurable hf hg R).aestronglyMeasurable)
    ((eventually_ge_atTop 1).mono fun R hR => Eventually.of_forall (hC R hR))
    (dominant_integrable.const_mul C) (Eventually.of_forall fun p => ?_)
  exact (((hf.cont.tendsto _).comp (tendsto_rounded p.1)).mul
    ((hg.cont.tendsto _).comp (tendsto_rounded p.2))).mul_const _

/-- The lattice sum with the pair function of the cells is an exact integral. -/
theorem sum_eq_integral {f g : Space → ℝ} (hf : Test f) (hg : Test g) {R : ℝ} (hR : 1 ≤ R) :
    ∑' z : Site × Site, f (scaled R z.1) * g (scaled R z.2) * cellPair z.1 z.2
      = R ^ 6 * R ^ (-(5 / 4 : ℝ)) * ∫ p, steps f g R p := by
  have hR0 : (0 : ℝ) < R := by linarith
  have hhaar : (volume : Measure (Space × Space)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure Space).prod (volume : Measure Space)).IsAddHaarMeasure
  let whole : Space × Space → ℝ := fun p =>
    f (scaled R (cellOf p.1)) * g (scaled R (cellOf p.2)) * kernel p
  have hscale : ∀ p, whole (R • p) = R ^ (-(5 / 4 : ℝ)) * steps f g R p := by
    intro p
    have hk : kernel (R • p) = R ^ (-(5 / 4 : ℝ)) * kernel p := by
      simp only [kernel, Prod.smul_fst, Prod.smul_snd, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hR0]
      rw [Real.mul_rpow hR0.le (norm_nonneg _)]
      norm_num
    simp only [whole, hk, steps, rounded, Prod.smul_fst, Prod.smul_snd]
    ring
  have hint : Integrable whole := by
    rw [← integrable_comp_smul_iff (volume : Measure (Space × Space)) whole hR0.ne']
    simp only [hscale]
    exact (steps_integrable hf hg hR).const_mul _
  have hchange : ∫ p, whole p = R ^ 6 * R ^ (-(5 / 4 : ℝ)) * ∫ p, steps f g R p := by
    have h := Measure.integral_comp_smul (volume : Measure (Space × Space)) whole R
    have hdim : Module.finrank ℝ (Space × Space) = 6 := by simp
    simp only [hscale, integral_const_mul, hdim, smul_eq_mul] at h
    rw [abs_of_pos (by positivity)] at h
    rw [mul_assoc, h]
    field_simp
  let fiber : Site × Site → Set (Space × Space) := fun z => {p | (cellOf p.1, cellOf p.2) = z}
  have hcells : Measurable fun p : Space × Space => (cellOf p.1, cellOf p.2) :=
    (cellOf_measurable.comp measurable_fst).prodMk (cellOf_measurable.comp measurable_snd)
  have hmeas : ∀ z, MeasurableSet (fiber z) := fun z => hcells (measurableSet_singleton z)
  have hdisj : Pairwise (Function.onFun Disjoint fiber) := fun z w hzw =>
    Set.disjoint_left.mpr fun p hz hw => hzw (hz.symm.trans hw)
  have hunion : ⋃ z, fiber z = univ := by
    ext p
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨_, rfl⟩
  have hsum := hasSum_integral_iUnion (μ := (volume : Measure (Space × Space))) hmeas hdisj
    (f := whole) (by rw [hunion]; exact hint.integrableOn)
  rw [hunion, setIntegral_univ] at hsum
  rw [← hchange, ← hsum.tsum_eq]
  refine tsum_congr fun z => ?_
  have hon : ∀ p ∈ fiber z, whole p = f (scaled R z.1) * g (scaled R z.2) * kernel p := by
    intro p hp
    have hp' : (cellOf p.1, cellOf p.2) = z := hp
    simp only [whole, ← hp']
  rw [setIntegral_congr_fun (hmeas z) hon, integral_const_mul]
  rfl

/-- The block scale as an integral. -/
theorem blockScale_sq {R : ℝ} (hR : 1 ≤ R) :
    blockScale corr R = √(R ^ 6 * R ^ (-(5 / 4 : ℝ)) * ∫ p, steps gauss gauss R p) := by
  have h := sum_eq_integral (test_schwartz gaussSchwartz) (test_schwartz gaussSchwartz) hR
  simp only [coe_gaussSchwartz] at h
  rw [← h]
  rfl

/-- The limit of the normalization is positive. -/
theorem gauss_integral_pos : 0 < ∫ p : Space × Space, gauss p.1 * gauss p.2 * kernel p := by
  obtain ⟨C, hC⟩ := (test_schwartz gaussSchwartz).bound
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC 0)) (decay_pos 0)
  have hint : Integrable fun p : Space × Space => gauss p.1 * gauss p.2 * kernel p := by
    refine (dominant_integrable.const_mul (C * C)).mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hg : Measurable gauss := gaussSchwartz.continuous.measurable
      exact (((hg.comp measurable_fst).mul (hg.comp measurable_snd)).mul
        kernel_measurable).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Real.norm_of_nonneg (kernel_nonneg p), Real.norm_eq_abs,
        Real.norm_eq_abs, dominant]
      calc |gauss p.1| * |gauss p.2| * kernel p
          ≤ C * decay p.1 * (C * decay p.2) * kernel p :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hC _) (hC _) (abs_nonneg _)
              (mul_nonneg hC0 (decay_pos _).le)) (kernel_nonneg p)
        _ = C * C * (decay p.1 * decay p.2 * kernel p) := by ring
  rw [integral_pos_iff_support_of_nonneg
    (fun p => mul_nonneg (mul_nonneg (gauss_pos _).le (gauss_pos _).le) (kernel_nonneg p)) hint]
  have hopen : IsOpen {p : Space × Space | p.1 ≠ p.2} :=
    isOpen_ne_fun continuous_fst continuous_snd
  have hne : {p : Space × Space | p.1 ≠ p.2}.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : Space)
    exact ⟨(v, 0), hv⟩
  refine (hopen.measure_pos volume hne).trans_le (measure_mono fun p hp => ?_)
  have hdist : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  exact (mul_pos (mul_pos (gauss_pos _) (gauss_pos _)) (Real.rpow_pos_of_pos hdist _)).ne'

/-- The two-spin moments converge to the integral against the kernel. -/
theorem tendsto_pair (f g : 𝓢(Space, ℝ)) :
    Tendsto (fun R => latticeMoment corr R ![⇑f, ⇑g]) atTop
      (𝓝 ((∫ p : Space × Space, gauss p.1 * gauss p.2 * kernel p)⁻¹
        * ∫ p : Space × Space, f p.1 * g p.2 * kernel p)) := by
  have hf := test_schwartz f
  have hg := test_schwartz g
  have hgauss := tendsto_steps (test_schwartz gaussSchwartz) (test_schwartz gaussSchwartz)
  have hlim := (hgauss.inv₀ gauss_integral_pos.ne').mul (tendsto_steps hf hg)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hgauss.eventually_const_lt gauss_integral_pos]
    with R hR hpos
  have hR0 : (0 : ℝ) < R := by linarith
  have hfactor : 0 < R ^ 6 * R ^ (-(5 / 4 : ℝ)) := by positivity
  have hsum : ∑' z : Fin 2 → Site, (∏ i, (![⇑f, ⇑g] : Fin 2 → Space → ℝ) i (scaled R (z i)))
      * corr 2 z = R ^ 6 * R ^ (-(5 / 4 : ℝ)) * ∫ p, steps f g R p := by
    rw [← sum_eq_integral hf hg hR, ← (finTwoArrowEquiv Site).symm.tsum_eq]
    refine tsum_congr fun z => ?_
    simp [Fin.prod_univ_two, corr, finTwoArrowEquiv]
  have hsum' : ∫ p, steps (⇑gaussSchwartz) (⇑gaussSchwartz) R p = ∫ p, steps gauss gauss R p := rfl
  rw [latticeMoment, hsum, blockScale_sq hR, inv_pow, Real.sq_sqrt (by rw [← hsum']; positivity),
    hsum', mul_inv]
  field_simp

/-- Both inputs hold for these correlations. -/
theorem inputs_hold :
    ZeroFieldMoments corr (5 / 8) ∧
      PlusBoundaryBound corr (fun r => √(cubeAverage corr r)) := by
  refine ⟨⟨by norm_num, by norm_num, fun k f => ?_, ?_⟩, 1, fun r _ => by rw [one_mul]⟩
  · match k, f with
    | 0, f => exact ⟨1, by simp [latticeMoment, corr]⟩
    | 1, f => exact ⟨0, by simp [latticeMoment, corr]⟩
    | 2, f =>
      refine ⟨_, (tendsto_pair (f 0) (f 1)).congr fun R => ?_⟩
      congr 1
      funext i
      fin_cases i <;> rfl
    | k + 3, f => exact ⟨0, by simp [latticeMoment, corr]⟩
  · exact ⟨_, inv_pos.mpr gauss_integral_pos, fun f g => tendsto_pair f g⟩

end IsingMag.InputsExample

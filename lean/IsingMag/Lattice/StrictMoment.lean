-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Definitions

/-!
# A strict inequality for the second moment of a rotation invariant measure

`Γ` is a finite measure on `ℝ³` with finite second moment, invariant under rotations.  For some `m > 0`
the tail `T(s) = Γ(v₀ > s)` of its first marginal satisfies `T(s + u) ≤ exp (-m u) T(s)` for all
`s, u ≥ 0`.  Then `∫ |v|² dΓ ≤ 6 m⁻² Γ(ℝ³)`.  Equality would force the first marginal to be the
two-sided exponential law, so balls of radius `r` would have mass at most of order `r²`.  If balls are
heavier than that, the inequality is strict.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace IsingMag

/-- The tail of the first marginal. -/
noncomputable def timeTail (Γ : Measure Space) (s : ℝ) : ℝ := Γ.real {v : Space | s < v 0}

variable {Γ : Measure Space} [IsFiniteMeasure Γ]

theorem measurable_coord (i : Fin 3) : Measurable fun v : Space => v i :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.measurable

theorem measurableSet_tail (s : ℝ) : MeasurableSet {v : Space | s < v 0} :=
  measurableSet_lt measurable_const (measurable_coord 0)

/-- The tail at negative times. -/
theorem real_neg_tail (hrot : ∀ L : Space ≃ₗᵢ[ℝ] Space, Γ.map L = Γ) (s : ℝ) :
    Γ.real {v : Space | v 0 < -s} = timeTail Γ s := by
  have h : (Γ.map (LinearIsometryEquiv.neg ℝ : Space ≃ₗᵢ[ℝ] Space)).real {v : Space | s < v 0}
      = Γ.real {v : Space | v 0 < -s} := by
    rw [map_measureReal_apply (LinearIsometryEquiv.neg ℝ).continuous.measurable
      (measurableSet_tail s)]
    congr 1
    ext v
    simp [lt_neg]
  rw [← h, hrot, timeTail]

/-- The total mass in terms of the tail. -/
theorem mass_eq (hrot : ∀ L : Space ≃ₗᵢ[ℝ] Space, Γ.map L = Γ) :
    Γ.real univ = 2 * timeTail Γ 0 + Γ.real {v : Space | v 0 = 0} := by
  have hneg := real_neg_tail hrot 0
  rw [neg_zero] at hneg
  have hm1 : MeasurableSet {v : Space | v 0 < 0} :=
    measurableSet_lt (measurable_coord 0) measurable_const
  have hm2 : MeasurableSet {v : Space | v 0 = 0} :=
    measurableSet_eq_fun (measurable_coord 0) measurable_const
  have hcover : (univ : Set Space) = {v | 0 < v 0} ∪ ({v | v 0 < 0} ∪ {v | v 0 = 0}) := by
    ext v
    rcases lt_trichotomy (v 0) 0 with h | h | h <;> simp [h]
  rw [hcover, measureReal_union ?_ (hm1.union hm2), measureReal_union ?_ hm2, hneg, timeTail]
  · ring
  · exact Set.disjoint_left.mpr fun v (h : v 0 < 0) (h' : v 0 = 0) => h.ne h'
  · refine Set.disjoint_left.mpr fun v (h : 0 < v 0) h' => ?_
    rcases h' with h' | h'
    · exact lt_asymm h h'
    · exact h.ne' h'

/-- The second moment is three times the one of the first marginal. -/
theorem second_moment_eq (hrot : ∀ L : Space ≃ₗᵢ[ℝ] Space, Γ.map L = Γ)
    (hint : Integrable (fun v : Space => ‖v‖ ^ 2) Γ) :
    ∫ v, ‖v‖ ^ 2 ∂Γ = 3 * ∫ v : Space, (v 0) ^ 2 ∂Γ := by
  have hcoord : ∀ i, Integrable (fun v : Space => (v i) ^ 2) Γ := fun i =>
    hint.mono' ((measurable_coord i).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun v => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le v i) 2)
  have hsame : ∀ i, ∫ v : Space, (v i) ^ 2 ∂Γ = ∫ v : Space, (v 0) ^ 2 ∂Γ := by
    intro i
    let L : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 i)
    have h := integral_map (μ := Γ) (φ := L) L.continuous.measurable.aemeasurable
      (f := fun v : Space => (v 0) ^ 2)
      ((measurable_coord 0).pow_const 2).aestronglyMeasurable
    rw [hrot L] at h
    rw [h]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hv : (L v) 0 = v i := by
      simp [L, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
    simp only [hv]
  have hsum : ∀ v : Space, ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := fun v => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have h01 : Integrable (fun v : Space => (v 0) ^ 2 + (v 1) ^ 2) Γ := (hcoord 0).add (hcoord 1)
  simp only [hsum]
  rw [integral_add h01 (hcoord 2), integral_add (hcoord 0) (hcoord 1),
    hsame 1, hsame 2]
  ring

theorem timeTail_nonneg (s : ℝ) : 0 ≤ timeTail Γ s := measureReal_nonneg

theorem antitone_timeTail : Antitone (timeTail Γ) := fun _ _ hst =>
  measureReal_mono fun _ hv => lt_of_le_of_lt hst hv

/-- The second moment of the first marginal through the tail. -/
theorem marginal_moment_eq (hrot : ∀ L : Space ≃ₗᵢ[ℝ] Space, Γ.map L = Γ)
    (hint : Integrable (fun v : Space => ‖v‖ ^ 2) Γ) :
    IntegrableOn (fun s : ℝ => s * timeTail Γ s) (Ioi 0) ∧
      ∫ v : Space, (v 0) ^ 2 ∂Γ = 4 * ∫ s in Ioi (0 : ℝ), s * timeTail Γ s := by
  have hsq : Integrable (fun v : Space => (v 0) ^ 2) Γ :=
    hint.mono' ((measurable_coord 0).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun v => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le v 0) 2)
  have hmeas : Measurable fun s : ℝ => s * timeTail Γ s :=
    measurable_id.mul antitone_timeTail.measurable
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun s => s * timeTail Γ s :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
      mul_nonneg (le_of_lt hs) (timeTail_nonneg s)
  have hset : ∀ s ∈ Ioi (0 : ℝ), Γ {v : Space | s < |v 0|} * ENNReal.ofReal (s ^ ((2 : ℝ) - 1))
      = ENNReal.ofReal 2 * ENNReal.ofReal (s * timeTail Γ s) := by
    intro s hs
    have hs0 : 0 < s := hs
    have hunion : {v : Space | s < |v 0|} = {v | s < v 0} ∪ {v | v 0 < -s} := by
      ext v
      simp only [mem_setOf_eq, mem_union, lt_abs]
      exact or_congr Iff.rfl lt_neg
    have hreal : Γ.real {v : Space | s < |v 0|} = 2 * timeTail Γ s := by
      rw [hunion, measureReal_union ?_ (measurableSet_lt (measurable_coord 0) measurable_const),
        real_neg_tail hrot, timeTail]
      · ring
      · exact Set.disjoint_left.mpr fun v (h : s < v 0) (h' : v 0 < -s) => by linarith
    rw [← ofReal_measureReal, hreal, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      ← ENNReal.ofReal_mul (by have := timeTail_nonneg (Γ := Γ) s; positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hlayer : ENNReal.ofReal (∫ v : Space, (v 0) ^ 2 ∂Γ)
      = ENNReal.ofReal 4 * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s * timeTail Γ s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun v => sq_nonneg _)]
    have h := lintegral_rpow_eq_lintegral_meas_lt_mul Γ (f := fun v : Space => |v 0|)
      (Eventually.of_forall fun v => abs_nonneg _) (measurable_coord 0).abs.aemeasurable
      (p := 2) (by norm_num)
    have hl : ∫⁻ v : Space, ENNReal.ofReal ((v 0) ^ 2) ∂Γ
        = ∫⁻ v : Space, ENNReal.ofReal (|v 0| ^ (2 : ℝ)) ∂Γ :=
      lintegral_congr fun v => by rw [Real.rpow_two, sq_abs]
    rw [hl, h, setLIntegral_congr_fun measurableSet_Ioi hset,
      lintegral_const_mul _ hmeas.ennreal_ofReal, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hI : IntegrableOn (fun s : ℝ => s * timeTail Γ s) (Ioi 0) := by
    refine (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hnn).mp fun htop => ?_
    rw [htop, ENNReal.mul_top (by simp)] at hlayer
    exact ENNReal.ofReal_ne_top hlayer
  refine ⟨hI, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI hnn, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun v => sq_nonneg _)
      (mul_nonneg (by norm_num) (integral_nonneg_of_ae hnn))] at hlayer
  exact hlayer

/-- Twice the tail at zero is at most the total mass. -/
theorem two_mul_tail_zero_le (hrot : ∀ L : Space ≃ₗᵢ[ℝ] Space, Γ.map L = Γ) :
    2 * timeTail Γ 0 ≤ Γ.real univ := by
  rw [mass_eq hrot]
  linarith [measureReal_nonneg (μ := Γ) (s := {v : Space | v 0 = 0})]

/-- The cosine transform of the exponential density. -/
theorem integral_cos_mul_exp {m : ℝ} (hm : 0 < m) (q : ℝ) :
    ∫ x in Ioi (0 : ℝ), m * Real.exp (-(m * x)) * Real.cos (q * x) = m ^ 2 / (m ^ 2 + q ^ 2) := by
  have hre : (-(m : ℂ) + q * Complex.I).re < 0 := by simp [hm]
  have h := congrArg Complex.re (integral_exp_mul_complex_Ioi hre 0)
  have h' : ∫ x in Ioi (0 : ℝ), (Complex.exp ((-(m : ℂ) + q * Complex.I) * x)).re
      = (∫ x in Ioi (0 : ℝ), Complex.exp ((-(m : ℂ) + q * Complex.I) * x)).re :=
    integral_re (integrableOn_exp_mul_complex_Ioi hre 0)
  rw [← h'] at h
  have hfun : ∀ x : ℝ, (Complex.exp ((-(m : ℂ) + q * Complex.I) * x)).re
      = Real.exp (-(m * x)) * Real.cos (q * x) := fun x => by
    rw [Complex.exp_re]
    simp
  simp only [hfun] at h
  simp only [mul_assoc]
  rw [integral_const_mul, h]
  have hpos : 0 < m ^ 2 + q ^ 2 := by positivity
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.div_re, Complex.neg_re,
    Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.neg_im, Complex.one_im, Complex.normSq_apply,
    Complex.add_im, Complex.mul_im]
  have hne : m ^ 2 + q ^ 2 ≠ 0 := hpos.ne'
  have hden : (-m + (0 - 0 * 1)) * (-m + (0 - 0 * 1))
      + (-0 + (q * 1 + 0)) * (-0 + (q * 1 + 0)) = m ^ 2 + q ^ 2 := by ring
  rw [hden]
  field_simp
  ring

/-- The part of the first marginal on positive times is a multiple of the exponential law. -/
theorem marginal_eq_exponential {m : ℝ} (hm : 0 < m)
    (hexp : ∀ s : ℝ, 0 ≤ s → timeTail Γ s = Real.exp (-(m * s)) * timeTail Γ 0) :
    (Γ.restrict {v : Space | 0 < v 0}).map (fun v : Space => v 0)
      = ENNReal.ofReal (timeTail Γ 0) • ProbabilityTheory.expMeasure m := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hm
  refine Measure.ext_of_Iic _ _ fun a => ?_
  have hcdf : (ProbabilityTheory.expMeasure m).real (Iic a)
      = if 0 ≤ a then 1 - Real.exp (-(m * a)) else 0 := by
    rw [← ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_expMeasure_eq hm]
  rw [Measure.map_apply (measurable_coord 0) measurableSet_Iic,
    Measure.restrict_apply (measurable_coord 0 measurableSet_Iic), Measure.smul_apply,
    smul_eq_mul, ← ofReal_measureReal, ← ofReal_measureReal (μ := ProbabilityTheory.expMeasure m),
    ← ENNReal.ofReal_mul (timeTail_nonneg 0), hcdf]
  congr 1
  split_ifs with ha
  · have hset : (fun v : Space => v 0) ⁻¹' Iic a ∩ {v : Space | 0 < v 0}
        = {v : Space | 0 < v 0} \ {v : Space | a < v 0} := by
      ext v
      simp [and_comm]
    have hsub : {v : Space | a < v 0} ⊆ {v : Space | 0 < v 0} := fun v hv =>
      lt_of_le_of_lt ha hv
    rw [hset, measureReal_diff hsub (measurableSet_tail a)]
    change timeTail Γ 0 - timeTail Γ a = _
    rw [hexp a ha]
    ring
  · have hset : (fun v : Space => v 0) ⁻¹' Iic a ∩ {v : Space | 0 < v 0} = ∅ := by
      ext v
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_setOf_eq, mem_empty_iff_false, iff_false,
        not_and, not_lt]
      intro h
      linarith
    rw [hset]
    simp

/-- The cosine transform of the first marginal on positive times. -/
theorem integral_cos_pos {m : ℝ} (hm : 0 < m)
    (hexp : ∀ s : ℝ, 0 ≤ s → timeTail Γ s = Real.exp (-(m * s)) * timeTail Γ 0) (q : ℝ) :
    ∫ v in {v : Space | 0 < v 0}, Real.cos (q * v 0) ∂Γ
      = timeTail Γ 0 * (m ^ 2 / (m ^ 2 + q ^ 2)) := by
  have hcos : Measurable fun x : ℝ => Real.cos (q * x) := by fun_prop
  have h := integral_map (μ := Γ.restrict {v : Space | 0 < v 0}) (φ := fun v : Space => v 0)
    (measurable_coord 0).aemeasurable (f := fun x => Real.cos (q * x)) hcos.aestronglyMeasurable
  rw [← h, marginal_eq_exponential hm hexp, integral_smul_measure,
    ENNReal.toReal_ofReal (timeTail_nonneg 0), smul_eq_mul]
  congr 1
  have hdens : ProbabilityTheory.expMeasure m
      = volume.withDensity (ProbabilityTheory.exponentialPDF m) := rfl
  have hpdf : Measurable (ProbabilityTheory.exponentialPDF m) :=
    (ProbabilityTheory.measurable_exponentialPDFReal m).ennreal_ofReal
  have hfin : ∀ᵐ x : ℝ, ProbabilityTheory.exponentialPDF m x < ⊤ :=
    Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  change ∫ x : ℝ, Real.cos (q * x) ∂(ProbabilityTheory.expMeasure m) = _
  rw [hdens, integral_withDensity_eq_integral_toReal_smul hpdf hfin, ← integral_cos_mul_exp hm q,
    ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ProbabilityTheory.exponentialPDF_eq, smul_eq_mul]
  by_cases hx : 0 ≤ x
  · rw [if_pos hx, indicator_of_mem (mem_Ici.mpr hx), ENNReal.toReal_ofReal (by positivity)]
  · rw [if_neg hx, indicator_of_notMem (by simpa using hx)]
    simp

/-- If the tail is exactly exponential and there is no mass at time zero, the characteristic function
is the one of the free field. -/
theorem char_of_exponential {m : ℝ} (hm : 0 < m)
    (hrot : ∀ L : Space ≃ₗᵢ[ℝ] Space, Γ.map L = Γ)
    (hexp : ∀ s : ℝ, 0 ≤ s → timeTail Γ s = Real.exp (-(m * s)) * timeTail Γ 0)
    (hzero : Γ.real {v : Space | v 0 = 0} = 0) (ξ : Space) :
    ∫ v : Space, Real.cos (inner ℝ v ξ) ∂Γ = Γ.real univ * (m ^ 2 / (m ^ 2 + ‖ξ‖ ^ 2)) := by
  set q := ‖ξ‖ with hq
  let g : Space → ℝ := fun v => Real.cos (q * v 0)
  have hgm : Measurable g := by
    have := measurable_coord 0
    fun_prop
  have hgint : Integrable g Γ := (integrable_const (1 : ℝ)).mono' hgm.aestronglyMeasurable
    (Eventually.of_forall fun v => Real.abs_cos_le_one _)
  -- rotate `ξ` to the time axis
  have hrotate : ∫ v : Space, Real.cos (inner ℝ v ξ) ∂Γ = ∫ v, g v ∂Γ := by
    let e : Space := EuclideanSpace.single 0 q
    have hnorm : ‖ξ‖ = ‖e‖ := by simp [e, hq]
    let L : Space ≃ₗᵢ[ℝ] Space := (ℝ ∙ (ξ - e))ᗮ.reflection
    have hL : L ξ = e := Submodule.reflection_sub hnorm
    have h := integral_map (μ := Γ) (φ := L) L.continuous.measurable.aemeasurable (f := g)
      hgm.aestronglyMeasurable
    rw [hrot L] at h
    rw [h]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hv : inner ℝ v ξ = q * (L v) 0 := by
      rw [← L.inner_map_map v ξ, hL]
      simp [e, EuclideanSpace.inner_single_right]
    simp only [g, hv]
  -- the two half spaces have the same integral
  have hmP := measurableSet_tail 0
  have hmN : MeasurableSet {v : Space | v 0 < 0} :=
    measurableSet_lt (measurable_coord 0) measurable_const
  have hsym : ∫ v in {v : Space | v 0 < 0}, g v ∂Γ = ∫ v in {v : Space | 0 < v 0}, g v ∂Γ := by
    let L : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
    have h := setIntegral_map (μ := Γ) (g := L) (f := g) hmN hgm.aestronglyMeasurable
      L.continuous.measurable.aemeasurable
    rw [hrot L] at h
    rw [h]
    have hset : L ⁻¹' {v : Space | v 0 < 0} = {v : Space | 0 < v 0} := by
      ext v
      simp [L]
    rw [hset]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp [g, L]
  have hcompl : ∫ v in {v : Space | 0 < v 0}ᶜ, g v ∂Γ = ∫ v in {v : Space | v 0 < 0}, g v ∂Γ := by
    refine setIntegral_congr_set ?_
    have hnull : Γ {v : Space | v 0 = 0} = 0 := by
      rwa [measureReal_eq_zero_iff] at hzero
    have hae : ∀ᵐ v ∂Γ, v 0 ≠ 0 := by
      rw [ae_iff]
      simpa using hnull
    filter_upwards [hae] with v hv
    refine propext ?_
    change ¬ (0 < v 0) ↔ v 0 < 0
    rw [not_lt]
    exact ⟨fun h => lt_of_le_of_ne h hv, le_of_lt⟩
  rw [hrotate, ← integral_add_compl hmP hgint, hcompl, hsym, mass_eq hrot, hzero, add_zero]
  have h := integral_cos_pos hm hexp q
  change ∫ v in {v : Space | 0 < v 0}, g v ∂Γ = _ at h
  rw [h]
  ring

/-- The weight `exp (-|ξ|² / 2) / |ξ|²` is integrable in three dimensions. -/
theorem integrable_gauss_div_sq :
    Integrable fun ξ : Space => Real.exp (-(1 / 2) * ‖ξ‖ ^ 2) / ‖ξ‖ ^ 2 := by
  have h := (integrable_fun_norm_addHaar (volume : Measure Space)
    (f := fun ρ : ℝ => Real.exp (-(1 / 2) * ρ ^ 2) / ρ ^ 2)).mpr ?_
  · exact h
  · have hdim : Module.finrank ℝ Space - 1 = 2 := by simp
    rw [hdim]
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
      (s := Ioi 0)).congr_fun (fun ρ hρ => ?_) measurableSet_Ioi
    have hρ0 : ρ ≠ 0 := ne_of_gt hρ
    simp only [smul_eq_mul]
    field_simp

/-- The Gaussian weight is integrable. -/
theorem integrable_gauss : Integrable fun ξ : Space => Real.exp (-(1 / 2) * ‖ξ‖ ^ 2) := by
  have hb : 0 < ((1 / 2 : ℝ) : ℂ).re := by norm_num
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : Space)).norm.congr
    (Eventually.of_forall fun ξ => ?_)
  have : -((1 / 2 : ℝ) : ℂ) * ‖ξ‖ ^ 2 + 0 * (inner ℝ (0 : Space) ξ : ℝ)
      = ((-(1 / 2) * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  simp only [this, Complex.norm_exp, Complex.ofReal_re]

/-- The Fourier integral of the Gaussian weight. -/
theorem integral_gauss_cos (w : Space) :
    ∫ ξ : Space, Real.exp (-(1 / 2) * ‖ξ‖ ^ 2) * Real.cos (inner ℝ w ξ)
      = (2 * Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-‖w‖ ^ 2 / 2) := by
  have hb : 0 < ((1 / 2 : ℝ) : ℂ).re := by norm_num
  have h := congrArg Complex.re (GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb Complex.I w)
  have hint : Integrable fun ξ : Space =>
      Complex.exp (-((1 / 2 : ℝ) : ℂ) * ‖ξ‖ ^ 2 + Complex.I * (inner ℝ w ξ : ℝ)) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb Complex.I w
  have h' : ∫ ξ : Space,
      (Complex.exp (-((1 / 2 : ℝ) : ℂ) * ‖ξ‖ ^ 2 + Complex.I * (inner ℝ w ξ : ℝ))).re = _ :=
    integral_re hint
  have hfun : ∀ ξ : Space,
      (Complex.exp (-((1 / 2 : ℝ) : ℂ) * ‖ξ‖ ^ 2 + Complex.I * (inner ℝ w ξ : ℝ))).re
        = Real.exp (-(1 / 2) * ‖ξ‖ ^ 2) * Real.cos (inner ℝ w ξ) := fun ξ => by
    have : -((1 / 2 : ℝ) : ℂ) * ‖ξ‖ ^ 2 + Complex.I * (inner ℝ w ξ : ℝ)
        = ((-(1 / 2) * ‖ξ‖ ^ 2 : ℝ) : ℂ) + ((inner ℝ w ξ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_add_mul_I, ← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.add_re,
      Complex.mul_I_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im, neg_zero, add_zero]
  simp only [hfun] at h'
  rw [h']
  refine h.trans ?_
  have hdim : (Module.finrank ℝ Space : ℂ) / 2 = ((3 / 2 : ℝ) : ℂ) := by
    simp
  have hbase : (Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast
    ring
  have hexp : Complex.I ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * ((1 / 2 : ℝ) : ℂ)) = ((-‖w‖ ^ 2 / 2 : ℝ) : ℂ) := by
    rw [Complex.I_sq]
    push_cast
    ring
  rw [hdim, hbase, hexp, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Then balls of radius `r` have mass at most of order `r²`. -/
theorem ball_le_of_exponential {m : ℝ} (hm : 0 < m)
    (hrot : ∀ L : Space ≃ₗᵢ[ℝ] Space, Γ.map L = Γ)
    (hexp : ∀ s : ℝ, 0 ≤ s → timeTail Γ s = Real.exp (-(m * s)) * timeTail Γ 0)
    (hzero : Γ.real {v : Space | v 0 = 0} = 0) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → Γ.real (Metric.closedBall 0 r) ≤ C * r ^ 2 := by
  let γ : Space → ℝ := fun ξ => Real.exp (-(1 / 2) * ‖ξ‖ ^ 2)
  have hγ0 : ∀ ξ, 0 < γ ξ := fun ξ => Real.exp_pos _
  have hγ : Integrable γ := integrable_gauss
  set K := ∫ ξ : Space, γ ξ / ‖ξ‖ ^ 2 with hK
  set c₀ : ℝ := (2 * Real.pi) ^ (3 / 2 : ℝ) with hc₀
  have hc0 : 0 < c₀ := by positivity
  refine ⟨Γ.real univ * m ^ 2 * K / (c₀ * Real.exp (-1 / 2)), fun r hr => ?_⟩
  -- the double integral in both orders
  have hdouble : Integrable (fun p : Space × Space => γ p.2 * Real.cos (inner ℝ (r⁻¹ • p.1) p.2))
      (Γ.prod volume) := by
    refine ((integrable_const (1 : ℝ)).mul_prod hγ).mono' ?_ (Eventually.of_forall fun p => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      fun_prop
    · rw [norm_mul, one_mul, Real.norm_of_nonneg (hγ0 _).le]
      exact mul_le_of_le_one_right (hγ0 _).le (Real.abs_cos_le_one _)
  have hswap := integral_integral_swap
    (f := fun v ξ : Space => γ ξ * Real.cos (inner ℝ (r⁻¹ • v) ξ)) hdouble
  have hleft : ∀ v : Space, ∫ ξ, γ ξ * Real.cos (inner ℝ (r⁻¹ • v) ξ)
      = c₀ * Real.exp (-‖r⁻¹ • v‖ ^ 2 / 2) := fun v => integral_gauss_cos _
  have hright : ∀ ξ : Space, ∫ v, γ ξ * Real.cos (inner ℝ (r⁻¹ • v) ξ) ∂Γ
      = γ ξ * (Γ.real univ * (m ^ 2 / (m ^ 2 + ‖r⁻¹ • ξ‖ ^ 2))) := fun ξ => by
    rw [integral_const_mul, ← char_of_exponential hm hrot hexp hzero]
    simp only [real_inner_smul_left, real_inner_smul_right]
  simp only [hleft, hright] at hswap
  -- the lower bound on the ball
  have hlower : c₀ * Real.exp (-1 / 2) * Γ.real (Metric.closedBall 0 r)
      ≤ ∫ v, c₀ * Real.exp (-‖r⁻¹ • v‖ ^ 2 / 2) ∂Γ := by
    have hint : Integrable (fun v : Space => c₀ * Real.exp (-‖r⁻¹ • v‖ ^ 2 / 2)) Γ := by
      refine (integrable_const c₀).mono' ?_ (Eventually.of_forall fun v => ?_)
      · refine Measurable.aestronglyMeasurable ?_
        fun_prop
      · rw [Real.norm_of_nonneg (by positivity)]
        refine mul_le_of_le_one_right hc0.le (Real.exp_le_one_iff.mpr ?_)
        have : 0 ≤ ‖r⁻¹ • v‖ ^ 2 := by positivity
        linarith
    calc c₀ * Real.exp (-1 / 2) * Γ.real (Metric.closedBall 0 r)
        = ∫ _v in Metric.closedBall (0 : Space) r, c₀ * Real.exp (-1 / 2) ∂Γ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ v in Metric.closedBall (0 : Space) r, c₀ * Real.exp (-‖r⁻¹ • v‖ ^ 2 / 2) ∂Γ := by
          refine setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn
            Metric.isClosed_closedBall.measurableSet fun v hv => ?_
          have hv1 : ‖r⁻¹ • v‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hr, mul_one]
            simpa using hv
          have hv2 : ‖r⁻¹ • v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv1
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc0.le
          linarith
      _ ≤ _ := setIntegral_le_integral hint (Eventually.of_forall fun v => by positivity)
  -- the upper bound of the transform
  have hupper : ∫ ξ : Space, γ ξ * (Γ.real univ * (m ^ 2 / (m ^ 2 + ‖r⁻¹ • ξ‖ ^ 2)))
      ≤ Γ.real univ * m ^ 2 * K * r ^ 2 := by
    have hI : Integrable fun ξ : Space => Γ.real univ * m ^ 2 * r ^ 2 * (γ ξ / ‖ξ‖ ^ 2) :=
      integrable_gauss_div_sq.const_mul _
    have hne : ∀ᵐ ξ : Space, ξ ≠ 0 := by
      rw [ae_iff]
      simp
    calc _ ≤ ∫ ξ : Space, Γ.real univ * m ^ 2 * r ^ 2 * (γ ξ / ‖ξ‖ ^ 2) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun ξ => ?_) hI ?_
          · have := (hγ0 ξ).le
            positivity
          · filter_upwards [hne] with ξ hξ
            have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
            have hN : 0 ≤ Γ.real univ := measureReal_nonneg
            have h1 : m ^ 2 / (m ^ 2 + ‖r⁻¹ • ξ‖ ^ 2) ≤ m ^ 2 * r ^ 2 / ‖ξ‖ ^ 2 := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity)
                (by positivity)]
              have h2 : (r⁻¹ * ‖ξ‖) ^ 2 * r ^ 2 = ‖ξ‖ ^ 2 := by field_simp
              nlinarith [mul_nonneg (sq_nonneg m) (mul_nonneg (sq_nonneg m) (sq_nonneg r))]
            calc γ ξ * (Γ.real univ * (m ^ 2 / (m ^ 2 + ‖r⁻¹ • ξ‖ ^ 2)))
                ≤ γ ξ * (Γ.real univ * (m ^ 2 * r ^ 2 / ‖ξ‖ ^ 2)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hN) (hγ0 ξ).le
              _ = Γ.real univ * m ^ 2 * r ^ 2 * (γ ξ / ‖ξ‖ ^ 2) := by ring
      _ = Γ.real univ * m ^ 2 * K * r ^ 2 := by
          rw [integral_const_mul]
          ring
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact (hlower.trans_eq hswap).trans hupper

/-- The first moment of the exponential density. -/
theorem integral_mul_exp {m : ℝ} (hm : 0 < m) :
    ∫ s in Ioi (0 : ℝ), s * Real.exp (-(m * s)) = 1 / m ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := m) (by norm_num) hm
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  simp only [h1, Real.rpow_one, Real.Gamma_two, mul_one, Real.rpow_two] at h
  rw [h, one_div_pow]

/-- **The strict inequality.** -/
theorem second_moment_lt {m : ℝ} (hm : 0 < m)
    (hrot : ∀ L : Space ≃ₗᵢ[ℝ] Space, Γ.map L = Γ)
    (hint : Integrable (fun v : Space => ‖v‖ ^ 2) Γ)
    (htail : ∀ s u : ℝ, 0 ≤ s → 0 ≤ u →
      timeTail Γ (s + u) ≤ Real.exp (-(m * u)) * timeTail Γ s)
    (hball : ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      c * r ^ (2 - ε) ≤ Γ.real (Metric.closedBall 0 r)) :
    ∫ v, ‖v‖ ^ 2 ∂Γ < 6 / m ^ 2 * Γ.real univ := by
  obtain ⟨hI, hmom⟩ := marginal_moment_eq hrot hint
  set T := timeTail Γ 0 with hT
  have hmass := mass_eq hrot
  have hrest : 0 ≤ Γ.real {v : Space | v 0 = 0} := measureReal_nonneg
  have hexpI : IntegrableOn (fun s : ℝ => s * Real.exp (-(m * s))) (Ioi 0) := by
    by_contra h
    have h0 := integral_mul_exp hm
    rw [integral_undef h] at h0
    have : 0 < 1 / m ^ 2 := by positivity
    linarith
  have hbound : ∀ s, 0 ≤ s → timeTail Γ s ≤ Real.exp (-(m * s)) * T := fun s hs => by
    have := htail 0 s le_rfl hs
    rwa [zero_add] at this
  have hD : IntegrableOn (fun s : ℝ => s * (Real.exp (-(m * s)) * T) - s * timeTail Γ s) (Ioi 0) :=
    ((hexpI.mul_const T).congr (Eventually.of_forall fun s => mul_assoc _ _ _)).sub hI
  have hDint : ∫ s in Ioi (0 : ℝ), (s * (Real.exp (-(m * s)) * T) - s * timeTail Γ s)
      = T / m ^ 2 - ∫ s in Ioi (0 : ℝ), s * timeTail Γ s := by
    rw [integral_sub ((hexpI.mul_const T).congr (Eventually.of_forall fun s => mul_assoc _ _ _)) hI]
    congr 1
    simp only [← mul_assoc]
    rw [integral_mul_const, integral_mul_exp hm]
    ring
  have hDnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun s => s * (Real.exp (-(m * s)) * T) - s * timeTail Γ s :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
      have hs0 : 0 < s := hs
      have := mul_le_mul_of_nonneg_left (hbound s hs0.le) hs0.le
      simp only [Pi.zero_apply]
      linarith
  have hDpos := integral_nonneg_of_ae hDnn
  rw [second_moment_eq hrot hint, hmom]
  by_contra hcon
  rw [not_lt] at hcon
  -- equality everywhere
  set I := ∫ s in Ioi (0 : ℝ), s * timeTail Γ s with hIdef
  have hm2 : 0 < m ^ 2 := by positivity
  rw [hDint] at hDpos
  have hcon' : 6 / m ^ 2 * (2 * T + Γ.real {v : Space | v 0 = 0}) ≤ 12 * I := by
    rw [← hmass]
    linarith
  have hsplit : 6 / m ^ 2 * (2 * T + Γ.real {v : Space | v 0 = 0})
      = 12 * (T / m ^ 2) + 6 / m ^ 2 * Γ.real {v : Space | v 0 = 0} := by ring
  have hrest' : 0 ≤ 6 / m ^ 2 * Γ.real {v : Space | v 0 = 0} := by positivity
  have hzero : Γ.real {v : Space | v 0 = 0} = 0 := by
    have h0 : 6 / m ^ 2 * Γ.real {v : Space | v 0 = 0} = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (by positivity)
    · exact h
  have hDzero : ∫ s in Ioi (0 : ℝ), (s * (Real.exp (-(m * s)) * T) - s * timeTail Γ s) = 0 := by
    rw [hDint]
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae hDnn hD).mp hDzero
  have hexp : ∀ s : ℝ, 0 ≤ s → timeTail Γ s = Real.exp (-(m * s)) * T := by
    intro s hs
    refine le_antisymm (hbound s hs) (not_lt.mp fun hlt => ?_)
    have hne : (ae (volume.restrict (Ioi s))).NeBot := ae_restrict_neBot.mpr (by simp)
    obtain ⟨x, hx, hxs⟩ := ((ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hs) hae).and
      (ae_restrict_mem measurableSet_Ioi)).exists
    have hxs' : s < x := hxs
    have hx0 : 0 < x := lt_of_le_of_lt hs hxs'
    have h1 := htail s (x - s) hs (by linarith)
    rw [add_sub_cancel] at h1
    have h2 : Real.exp (-(m * (x - s))) * timeTail Γ s < Real.exp (-(m * x)) * T := by
      calc _ < Real.exp (-(m * (x - s))) * (Real.exp (-(m * s)) * T) :=
            mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
        _ = Real.exp (-(m * x)) * T := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 2
            ring
    have h3 := mul_lt_mul_of_pos_left (h1.trans_lt h2) hx0
    simp only [Pi.zero_apply] at hx
    linarith
  obtain ⟨C, hC⟩ := ball_le_of_exponential hm hrot hexp hzero
  obtain ⟨c, ε, hc, hε, hlow⟩ := hball
  have hlim : Tendsto (fun r : ℝ => C * r ^ ε) (𝓝[>] 0) (𝓝 (C * 0)) := by
    refine Tendsto.const_mul C ?_
    have h := (Real.continuousAt_rpow_const 0 ε (Or.inr hε.le)).tendsto
    rw [Real.zero_rpow hε.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hle : c ≤ C * 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    have hr0 : 0 < r := hr.1
    have h1 := (hlow r hr0 hr.2.le).trans (hC r hr0)
    have h2 : r ^ (2 - ε) * r ^ ε = r ^ 2 := by
      rw [← Real.rpow_add hr0, sub_add_cancel, Real.rpow_two]
    have h3 : 0 < r ^ (2 - ε) := Real.rpow_pos_of_pos hr0 _
    refine le_of_mul_le_mul_right ?_ h3
    calc c * r ^ (2 - ε) ≤ C * r ^ 2 := h1
      _ = C * r ^ ε * r ^ (2 - ε) := by rw [← h2]; ring
  rw [mul_zero] at hle
  linarith

end IsingMag

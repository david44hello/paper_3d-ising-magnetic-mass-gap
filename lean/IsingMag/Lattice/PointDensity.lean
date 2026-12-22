-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PointMajorant
public import IsingMag.Lattice.CellIntegral
public import IsingMag.Lattice.LimitLaw

/-!
# The density of the joint cumulants of the limit field

The joint cumulant of the smeared fields at the scale `R` is an exact integral of the scaled cumulant at
the sites `⌊R x_i⌋` against the rounded tests.  The scaled cumulants converge at distinct points and
have one integrable majorant, so their limit is the density of the joint cumulants of the limit field.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Function
open scoped SchwartzMap

namespace IsingMag

/-! ### Locally uniform limits -/

/-- Locally uniform convergence to a continuous function is joint convergence. -/
theorem tendstoLocallyUniformlyOn_iff_joint {X κ : Type*} [TopologicalSpace X] {F : κ → X → ℝ}
    {f : X → ℝ} {l : Filter κ} {s : Set X} (hf : ContinuousOn f s) :
    TendstoLocallyUniformlyOn F f l s
      ↔ ∀ x ∈ s, Tendsto (fun p : κ × X => F p.1 p.2) (l ×ˢ 𝓝[s] x) (𝓝 (f x)) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  refine forall₂_congr fun x hx => ?_
  have hfx : Tendsto (fun p : κ × X => f p.2) (l ×ˢ 𝓝[s] x) (𝓝 (f x)) :=
    (hf x hx).tendsto.comp tendsto_snd
  rw [tendsto_uniformity_iff_dist_tendsto_zero]
  constructor
  · intro h
    have h1 : Tendsto (fun p : κ × X => F p.1 p.2 - f p.2) (l ×ˢ 𝓝[s] x) (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine h.congr fun p => ?_
      rw [Function.comp_apply, dist_comm, Real.dist_eq]
    simpa using h1.add hfx
  · intro h
    simpa using hfx.dist h

/-! ### The cumulants of the smeared fields -/

theorem measurable_spin_latticePoint (R : ℝ) :
    Measurable (uncurry fun (x : Space) (σ : Site → Bool) => spin (σ (latticePoint R x))) := by
  have h1 : Measurable fun p : Site × (Site → Bool) => spin (p.2 p.1) :=
    measurable_from_prod_countable_right fun z => (continuous_spin_apply z).measurable
  exact h1.comp (((measurable_latticePoint R).comp measurable_fst).prodMk measurable_snd)

/-- **The joint cumulant of the smeared fields at the scale `R`** is an integral of the scaled
cumulants. -/
theorem integrable_and_jointCumulant_magneticLaw {R : ℝ} (hR : 1 ≤ R) (t : ℝ) {n : ℕ}
    (f : Fin n → 𝓢(Space, ℝ)) :
    Integrable (fun x : Fin n → Space => (∏ i, f i (rounded R (x i))) * pointCumulant R t x) ∧
      jointCumulant (magneticLaw R t : Measure TemperedField)
          (fun (i : Fin n) (ω : TemperedField) => ω (f i))
        = ∫ x : Fin n → Space, (∏ i, f i (rounded R (x i))) * pointCumulant R t x := by
  set b := bScale criticalScale R with hb
  let coef : Finpartition (Finset.univ : Finset (Fin n)) → ℝ := fun π =>
    (-1) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ)
  let T : Finpartition (Finset.univ : Finset (Fin n)) → (Fin n → Space) → ℝ := fun π x =>
    (∏ i, b * f i (rounded R (x i))) * ∏ B ∈ π.parts, ∫ σ, ∏ i ∈ B, spin (σ (latticePoint R (x i)))
      ∂(criticalState (t / criticalScale R) : Measure (Site → Bool))
  have hg : ∀ i, Integrable fun x : Space => b * f i (rounded R x) := fun i =>
    (rounded_integrable (test_schwartz (f i)) hR).const_mul b
  have hT := fun π : Finpartition (Finset.univ : Finset (Fin n)) =>
    integrable_and_prod_integral_parts π (volume : Measure Space)
      (criticalState (t / criticalScale R) : Measure (Site → Bool)) hg
      (measurable_spin_latticePoint R) fun x σ => (abs_spin _).le
  have hfield : ∀ B : Finset (Fin n), ∫ ω : TemperedField, ∏ i ∈ B, ω (f i)
      ∂(magneticLaw R t : Measure TemperedField)
        = ∫ σ, ∏ i ∈ B, (∫ x, (b * f i (rounded R x)) * spin (σ (latticePoint R x)))
            ∂(criticalState (t / criticalScale R) : Measure (Site → Bool)) := by
    intro B
    have hc : Continuous fun T : TemperedField => ∏ i ∈ B, T (f i) :=
      continuous_finsetProd _ fun i _ => continuous_field_apply (f i)
    rw [integral_magneticLaw hR t hc.measurable.aestronglyMeasurable]
    simp only [blockField_eq_integral hR]
    rfl
  have hsum : ∀ x : Fin n → Space, (∏ i, f i (rounded R (x i))) * pointCumulant R t x
      = ∑ π, coef π * T π x := by
    intro x
    rw [pointCumulant, jointCumulant, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    change _ = _ * ((∏ i, b * f i (rounded R (x i))) * _)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  simp only [hsum]
  have hint : ∀ π, Integrable fun x : Fin n → Space => coef π * T π x := fun π =>
    (hT π).1.const_mul (coef π)
  refine ⟨integrable_finset_sum _ fun π _ => hint π, ?_⟩
  rw [integral_finset_sum _ fun π _ => hint π, jointCumulant]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [integral_const_mul]
  congr 1
  simp only [hfield]
  exact (hT π).2

/-! ### The limit -/

theorem pointCumulant_eq_sum (R t : ℝ) {n : ℕ} (x : Fin n → Space) :
    pointCumulant R t x = ∑ π : Finpartition (Finset.univ : Finset (Fin n)),
      (-1) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ)
        * ∏ B ∈ π.parts, scaledMoment R t (latticeTuple R x) B := by
  rw [pointCumulant, jointCumulant, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have h := prod_parts_pow π (bScale criticalScale R)
  rw [Fintype.card_fin] at h
  simp only [scaledMoment]
  rw [Finset.prod_mul_distrib, h]
  simp only [latticeTuple]
  ring

/-- The rounded tests are bounded by the decay of the points, uniformly in `R`. -/
theorem exists_prod_rounded_le {n : ℕ} (f : Fin n → 𝓢(Space, ℝ)) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ R : ℝ, 1 ≤ R → ∀ x : Fin n → Space, |∏ i, f i (rounded R (x i))| ≤ A * ∏ i, decay (x i) := by
  choose C hC using fun i => (test_schwartz (f i)).bound
  have hC0 : ∀ i, 0 ≤ C i := fun i =>
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC i 0)) (decay_pos 0)
  refine ⟨∏ i, (C i * 81), Finset.prod_nonneg fun i _ => mul_nonneg (hC0 i) (by norm_num),
    fun R hR x => ?_⟩
  rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => abs_rounded_le (hC i) hR (x i)

/-- The scaled cumulants at the sites `⌊R x_i⌋` have a bound that does not depend on `R`. -/
theorem exists_pointCumulant_bound {Δ : ℝ} (hin : CriticalInputs Δ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : Fin n → Space, Injective x →
      |pointCumulant R t x| ≤ C * spacePairing x := by
  obtain ⟨C, hC, h⟩ := exists_cumulant_bound hin ht n
  refine ⟨C * 3 ^ n, by positivity, fun R hR x hx => ?_⟩
  have h1 := pairingWeight_floor_le (R := R) (by linarith) hx
  rw [Fintype.card_fin] at h1
  rw [pointCumulant_eq, mul_assoc]
  exact (h R hR _).trans (mul_le_mul_of_nonneg_left h1 hC)

/-- **The density of the joint cumulants**, from the convergence of the moments at distinct points. -/
theorem point_density {Δ : ℝ} (hin : CriticalInputs Δ) (hconv : PointConvergence) : PointDensity := by
  intro t ht n _
  obtain ⟨S, hS⟩ := hconv t ht n
  let U : (Fin n → Space) → ℝ := fun x => ∑ π : Finpartition (Finset.univ : Finset (Fin n)),
    (-1) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ) * ∏ B ∈ π.parts, S B x
  have hUcont : ContinuousOn U {x | Injective x} :=
    continuousOn_finset_sum _ fun π _ => continuousOn_const.mul
      (continuousOn_finset_prod _ fun B _ => (hS B).1)
  have hUlim : TendstoLocallyUniformlyOn
      (fun (R : ℝ) (x : Fin n → Space) => pointCumulant R t x) U atTop {x | Injective x} := by
    rw [tendstoLocallyUniformlyOn_iff_joint hUcont]
    intro x hx
    simp only [pointCumulant_eq_sum]
    exact tendsto_finsetSum _ fun π _ => (tendsto_finsetProd _ fun B _ =>
      (tendstoLocallyUniformlyOn_iff_joint (hS B).1).mp (hS B).2 x hx).const_mul _
  refine ⟨U, hUcont, hUlim, fun f => ?_⟩
  obtain ⟨C, hC, hbound⟩ := exists_pointCumulant_bound hin ht n
  obtain ⟨A, hA, hf⟩ := exists_prod_rounded_le f
  let F : ℝ → (Fin n → Space) → ℝ := fun R x => (∏ i, f i (rounded R (x i))) * pointCumulant R t x
  let G : (Fin n → Space) → ℝ := fun x => A * C * ((∏ i, decay (x i)) * spacePairing x)
  have hG : Integrable G :=
    (integrable_weighted_pairing test_decay.cont.measurable (fun x => (decay_pos x).le)
      decay_le_one decay_integrable).const_mul (A * C)
  have hFG : ∀ R : ℝ, 1 ≤ R → ∀ x : Fin n → Space, Injective x → ‖F R x‖ ≤ G x := by
    intro R hR x hx
    rw [Real.norm_eq_abs]
    change |_ * _| ≤ A * C * _
    rw [abs_mul]
    refine (mul_le_mul (hf R hR x) (hbound R hR x hx) (abs_nonneg _)
      (mul_nonneg hA (Finset.prod_nonneg fun i _ => (decay_pos _).le))).trans (le_of_eq ?_)
    ring
  have hFlim : ∀ x : Fin n → Space, Injective x →
      Tendsto (fun R => F R x) atTop (𝓝 ((∏ i, f i (x i)) * U x)) := fun x hx =>
    (tendsto_finsetProd _ fun i _ => ((f i).continuous.tendsto _).comp (tendsto_rounded (x i))).mul
      (hUlim.tendsto_at hx)
  have hae : ∀ᵐ x : Fin n → Space, Injective x := ae_injective
  have hmeas : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable (F R) volume :=
    (eventually_ge_atTop 1).mono fun R hR =>
      (integrable_and_jointCumulant_magneticLaw hR t f).1.aestronglyMeasurable
  have hlim : Tendsto (fun R => ∫ x, F R x) atTop (𝓝 (∫ x, (∏ i, f i (x i)) * U x)) :=
    tendsto_integral_filter_of_dominated_convergence G hmeas
      ((eventually_ge_atTop 1).mono fun R hR => hae.mono fun x hx => hFG R hR x hx) hG
      (hae.mono fun x hx => hFlim x hx)
  constructor
  · -- the limit is measurable and has the same majorant
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hmeas
    have hseq : Tendsto (fun m : ℕ => max R₀ (m : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun m => le_max_right _ _) tendsto_natCast_atTop_atTop
    have hUmeas : AEStronglyMeasurable (fun x : Fin n → Space => (∏ i, f i (x i)) * U x) volume :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun m : ℕ => hR₀ _ (le_max_left R₀ (m : ℝ)))
        (hae.mono fun x hx => (hFlim x hx).comp hseq)
    refine hG.mono' hUmeas (hae.mono fun x hx => ?_)
    exact le_of_tendsto (hFlim x hx).norm
      ((eventually_ge_atTop 1).mono fun R hR => hFG R hR x hx)
  · refine tendsto_nhds_unique hlim ((cumulant_convergence hin t n f).congr'
      ((eventually_ge_atTop 1).mono fun R hR => ?_))
    exact (integrable_and_jointCumulant_magneticLaw hR t f).2

end IsingMag

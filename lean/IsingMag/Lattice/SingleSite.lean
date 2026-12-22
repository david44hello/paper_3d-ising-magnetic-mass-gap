-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Response

/-!
# The range on a single site

For one site the range is a multiple of the covariance with its spin:
`D_h(F, {y}) = 2 Cov_h(F, σ_y) / (1 - m²)`.  The factor is bounded uniformly for fields in a compact
interval.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

theorem agreeOn_true_eq (y : Site) :
    (agreeOn ((({y} : Finset Site)) : Set Site) fun _ => true)
      = fun σ : Site → Bool => 2⁻¹ * (1 + spin (σ y)) := by
  funext σ
  rw [coe_singleton, agreeOn_singleton]
  cases σ y <;> norm_num [spin]

theorem agreeOn_false_eq (y : Site) :
    (agreeOn ((({y} : Finset Site)) : Set Site) fun _ => false)
      = fun σ : Site → Bool => 2⁻¹ * (1 - spin (σ y)) := by
  funext σ
  rw [coe_singleton, agreeOn_singleton]
  cases σ y <;> norm_num [spin]

theorem stateExpect_half_add (g : Site → ℝ) {F K : (Site → Bool) → ℝ} (hF : Continuous F)
    (hK : Continuous K) (c : ℝ) :
    stateExpect β g (fun σ => 2⁻¹ * (F σ + c * K σ))
      = 2⁻¹ * (stateExpect β g F + c * stateExpect β g K) := by
  unfold stateExpect
  rw [integral_const_mul, integral_add (integrable_of_continuous hF _)
    ((integrable_of_continuous hK _).const_mul c), integral_const_mul]

include hβ hplus

theorem abs_magnetization_lt_one (h : ℝ) : |magnetization β h| < 1 := by
  have h1 := fun e => stateExpect_agreeOn_pos (β := β) hβ hplus (constField h)
    (l := atTop) (Λ := fun n : ℕ => cube n) (G := fun _ => constField h)
    (fun m => eventually_cube_subset m) (fun _ => Eventually.of_forall fun _ _ _ => rfl) {0} e
  have hone : stateExpect β (constField h) (fun _ => 1) = 1 := by simp [stateExpect]
  have hspin := stateExpect_spin hβ hplus h 0
  have hp := h1 true
  have hm := h1 false
  rw [agreeOn_true_eq] at hp
  rw [agreeOn_false_eq] at hm
  have e1 := stateExpect_half_add (β := β) (constField h) (F := fun _ => 1) continuous_const
    (continuous_spin_apply 0) 1
  have e2 := stateExpect_half_add (β := β) (constField h) (F := fun _ => 1) continuous_const
    (continuous_spin_apply 0) (-1)
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at e1 e2
  rw [e1, hone, hspin] at hp
  rw [e2, hone, hspin] at hm
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The range on one site. -/
theorem stateRange_singleton (h : ℝ) (y : Site) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    stateRange β (constField h) {y} F
      = 2 * covar β (constField h) F (fun σ => spin (σ y)) / (1 - magnetization β h ^ 2) := by
  have hm := abs_lt.mp (abs_magnetization_lt_one hβ hplus h)
  have hspin := stateExpect_spin hβ hplus h y
  have hone : stateExpect β (constField h) (fun _ => 1) = 1 := by simp [stateExpect]
  have hsc := continuous_spin_apply y
  have e1 := stateExpect_half_add (β := β) (constField h) (F := fun _ => 1) continuous_const hsc 1
  have e2 := stateExpect_half_add (β := β) (constField h) (F := fun _ => 1) continuous_const hsc (-1)
  have e3 := stateExpect_half_add (β := β) (constField h) hF
    (K := fun σ => F σ * spin (σ y)) (hF.mul hsc) 1
  have e4 := stateExpect_half_add (β := β) (constField h) hF
    (K := fun σ => F σ * spin (σ y)) (hF.mul hsc) (-1)
  rw [hone, hspin] at e1 e2
  rw [covar_eq β _ hF hsc, hspin, stateRange, pinnedRange]
  rw [setIntegral_agree, setIntegral_agree, agreeOn_true_eq, agreeOn_false_eq]
  have f1 : ∫ σ, 2⁻¹ * (1 + spin (σ y)) ∂(fieldState β (constField h) : Measure (Site → Bool))
      = 2⁻¹ * (1 + 1 * magnetization β h) := by
    rw [← e1]; simp only [stateExpect, one_mul]
  have f2 : ∫ σ, 2⁻¹ * (1 - spin (σ y)) ∂(fieldState β (constField h) : Measure (Site → Bool))
      = 2⁻¹ * (1 + -1 * magnetization β h) := by
    rw [← e2]; simp only [stateExpect, neg_mul, one_mul, ← sub_eq_add_neg]
  have f3 : ∫ σ, 2⁻¹ * (1 + spin (σ y)) * F σ ∂(fieldState β (constField h) : Measure (Site → Bool))
      = 2⁻¹ * (stateExpect β (constField h) F
        + 1 * stateExpect β (constField h) fun σ => F σ * spin (σ y)) := by
    rw [← e3]
    exact integral_congr_ae (Eventually.of_forall fun σ => by ring)
  have f4 : ∫ σ, 2⁻¹ * (1 - spin (σ y)) * F σ ∂(fieldState β (constField h) : Measure (Site → Bool))
      = 2⁻¹ * (stateExpect β (constField h) F
        + -1 * stateExpect β (constField h) fun σ => F σ * spin (σ y)) := by
    rw [← e4]
    exact integral_congr_ae (Eventually.of_forall fun σ => by ring)
  rw [f1, f2, f3, f4]
  have h1 : (0 : ℝ) < 1 + magnetization β h := by linarith
  have h2 : (0 : ℝ) < 1 - magnetization β h := by linarith
  have h3 : 1 - magnetization β h ^ 2 = (1 + magnetization β h) * (1 - magnetization β h) := by ring
  have h4 : 1 + -1 * magnetization β h = 1 - magnetization β h := by ring
  rw [h3, h4, one_mul]
  field_simp
  ring

/-- The range on one site against the covariance, uniformly on a compact interval of fields. -/
theorem exists_singleton_range_le {h₁ : ℝ} (hh₁ : 0 ≤ h₁) : ∃ C : ℝ, 0 < C ∧
    ∀ h, 0 ≤ h → h ≤ h₁ → ∀ (y : Site) (F : (Site → Bool) → ℝ), Continuous F → Monotone F →
      stateRange β (constField h) {y} F
        ≤ C * covar β (constField h) F fun σ => spin (σ y) := by
  have hmono := magnetization_mono dingSongSunComparison hβ hplus
  have hlo := (abs_lt.mp (abs_magnetization_lt_one hβ hplus 0)).1
  have hhi := (abs_lt.mp (abs_magnetization_lt_one hβ hplus h₁)).2
  set p := 1 + magnetization β 0
  set q := 1 - magnetization β h₁
  have hp : 0 < p := by simp only [p]; linarith
  have hq : 0 < q := by simp only [q]; linarith
  refine ⟨2 / (p * q), by positivity, fun h h0 h1 y F hF hFm => ?_⟩
  rw [stateRange_singleton hβ hplus h y hF, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_
    (covar_nonneg hβ hplus _ hF (continuous_spin_apply y) hFm (spin_monotone y))
  refine div_le_div_of_nonneg_left two_pos.le (by positivity) ?_
  have h2 : p ≤ 1 + magnetization β h := by have := hmono h0; simp only [p]; linarith
  have h3 : q ≤ 1 - magnetization β h := by have := hmono h1; simp only [q]; linarith
  calc p * q ≤ (1 + magnetization β h) * (1 - magnetization β h) :=
        mul_le_mul h2 h3 hq.le (hp.le.trans h2)
    _ = _ := by ring

end IsingMag

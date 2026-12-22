-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.StateBounds

/-!
# The covariance of two spins as a correlation of events

`Cov(σ_y, σ_x) = 4 (P(σ_y = σ_x = 1) - P(σ_y = 1) P(σ_x = 1))`.
-/

@[expose] public section

open MeasureTheory

namespace IsingMag

theorem spin_eq_indicator (y : Site) (σ : Site → Bool) :
    spin (σ y) = 2 * ((fun σ : Site → Bool => σ y) ⁻¹' {true}).indicator (fun _ => (1 : ℝ)) σ - 1 := by
  by_cases hy : σ y = true
  · rw [Set.indicator_of_mem (show σ ∈ (fun σ : Site → Bool => σ y) ⁻¹' {true} from hy), hy]
    norm_num [spin]
  · rw [Set.indicator_of_notMem (show σ ∉ (fun σ : Site → Bool => σ y) ⁻¹' {true} from hy)]
    rw [Bool.not_eq_true] at hy
    rw [hy]
    norm_num [spin]

theorem covar_spin_eq_events {β : ℝ} (g : Site → ℝ) (y x : Site) :
    covar β g (fun σ => spin (σ y)) (fun σ => spin (σ x))
      = 4 * ((fieldState β g : Measure (Site → Bool)).real
            ((fun σ : Site → Bool => σ y) ⁻¹' {true} ∩ (fun σ : Site → Bool => σ x) ⁻¹' {true})
          - (fieldState β g : Measure (Site → Bool)).real ((fun σ : Site → Bool => σ y) ⁻¹' {true})
            * (fieldState β g : Measure (Site → Bool)).real
              ((fun σ : Site → Bool => σ x) ⁻¹' {true})) := by
  set P := (fieldState β g : Measure (Site → Bool)) with hP
  set A := (fun σ : Site → Bool => σ y) ⁻¹' {true} with hA
  set B := (fun σ : Site → Bool => σ x) ⁻¹' {true} with hB
  have hAm : MeasurableSet A := measurable_pi_apply y (measurableSet_singleton true)
  have hBm : MeasurableSet B := measurable_pi_apply x (measurableSet_singleton true)
  have hind : ∀ G : Set (Site → Bool), MeasurableSet G →
      ∫ σ, G.indicator (fun _ => (1 : ℝ)) σ ∂P = P.real G := fun G hG => by
    rw [integral_indicator_const _ hG, smul_eq_mul, mul_one]
  have hint : ∀ G : Set (Site → Bool), MeasurableSet G →
      Integrable (G.indicator fun _ => (1 : ℝ)) P := fun G hG =>
    (integrable_const (1 : ℝ)).indicator hG
  have hone : ∫ _ : Site → Bool, (1 : ℝ) ∂P = 1 := by simp
  have hmean : ∀ (z : Site), MeasurableSet ((fun σ : Site → Bool => σ z) ⁻¹' {true}) →
      ∫ σ, spin (σ z) ∂P = 2 * P.real ((fun σ : Site → Bool => σ z) ⁻¹' {true}) - 1 := by
    intro z hz
    rw [integral_congr_ae (Filter.Eventually.of_forall (spin_eq_indicator z))]
    refine (integral_sub ((hint _ hz).const_mul 2) (integrable_const _)).trans ?_
    rw [integral_const_mul, hind _ hz, hone]
  have hprod : ∫ σ, spin (σ y) * spin (σ x) ∂P
      = 4 * P.real (A ∩ B) - 2 * P.real A - 2 * P.real B + 1 := by
    have h5 : ∀ σ : Site → Bool, spin (σ y) * spin (σ x)
        = (4 * (A ∩ B).indicator (fun _ => (1 : ℝ)) σ - 2 * A.indicator (fun _ => (1 : ℝ)) σ
          - 2 * B.indicator (fun _ => (1 : ℝ)) σ) + 1 := by
      intro σ
      rw [spin_eq_indicator y σ, spin_eq_indicator x σ, ← hA, ← hB]
      have h8 : (A ∩ B).indicator (fun _ => (1 : ℝ)) σ
          = A.indicator (fun _ => (1 : ℝ)) σ * B.indicator (fun _ => (1 : ℝ)) σ := by
        by_cases h1 : σ ∈ A
        · by_cases h2 : σ ∈ B
          · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
              Set.indicator_of_mem (show σ ∈ A ∩ B from ⟨h1, h2⟩), one_mul]
          · rw [Set.indicator_of_notMem h2,
              Set.indicator_of_notMem (fun h : σ ∈ A ∩ B => h2 h.2), mul_zero]
        · rw [Set.indicator_of_notMem h1,
            Set.indicator_of_notMem (fun h : σ ∈ A ∩ B => h1 h.1), zero_mul]
      rw [h8]
      ring
    have i1 := (hint _ (hAm.inter hBm)).const_mul 4
    have i2 := (hint _ hAm).const_mul 2
    have i3 := (hint _ hBm).const_mul 2
    rw [integral_congr_ae (Filter.Eventually.of_forall h5)]
    refine (integral_add ((i1.sub i2).sub i3) (integrable_const _)).trans ?_
    rw [hone]
    congr 1
    refine (integral_sub (i1.sub i2) i3).trans ?_
    rw [integral_const_mul, hind _ hBm]
    congr 1
    refine (integral_sub i1 i2).trans ?_
    rw [integral_const_mul, integral_const_mul, hind _ (hAm.inter hBm), hind _ hAm]
  rw [covar_eq β g (continuous_spin_apply y) (continuous_spin_apply x)]
  change ∫ σ, spin (σ y) * spin (σ x) ∂P - (∫ σ, spin (σ y) ∂P) * ∫ σ, spin (σ x) ∂P = _
  rw [hprod, hmean y hAm, hmean x hBm]
  ring

end IsingMag

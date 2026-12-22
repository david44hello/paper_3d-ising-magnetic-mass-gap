-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Definitions
public import IsingMag.Lattice.MassGap
public import IsingMag.Lattice.MassLimit
public import IsingMag.Lattice.UniformMixing

/-!
# Theorem 1.2 for the critical Ising model on `ℤ³`

Uniform mixing on the magnetic scale and the correlation length.  The hypotheses are printed results
of T. C. Huang, Hexagon 2612.02399v1, on the model at its critical coupling.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

/-- **Theorem 1.2 (Magnetic length and mixing).**  Given the printed results in the hypotheses, let
`h = t / s_R` with `|t|` in the compact interval `[t₀, t₁]` of `(0, ∞)`.  There are constants that
depend only on this interval with:

* (1.2): for `R ≥ 1`, a nonempty set `V` in the cube of radius `a`, `1 ≤ a ≤ R`, about `x`, a set
  `U` at distance at least `r ≥ C R` from `x`, and events `E` on `V` and `F` on `U` of positive
  probability, `|log (P_h(E ∩ F) / (P_h(E) P_h(F)))| ≤ C √(A_R / A_a) q_U exp (-c r / R)`, where
  `q_U = √(A_R / A_b)` if `U` lies in a cube of radius `b`, `1 ≤ b ≤ R`, and `q_U = 1` otherwise;
* (1.3): `c A_{n ∧ R} exp (-C n / R) ≤ K_h(x) ≤ C A_{n ∧ R} exp (-c n / R)` for all `x`, where
  `n = 1 ∨ |x|` with the maximum norm, and all sufficiently large `R`;
* the limit that defines the inverse correlation length along an axis exists and has order `1 / R`,
  for all sufficiently large `R`.

The correlation length is `|h| ^ (-1 / y_h + o(1))` as `h → 0`.  At each fixed `t ≠ 0` the inverse
length multiplied by `R` converges to the gap `m(t) = |t| ^ (1 / y_h) m₁` of Theorem 1.1, and so
does `R` times the best uniform rate of exponential decay in the Euclidean norm. -/
theorem magnetic_length (Δ : ℝ)
    (hlimit : ZeroFieldLimit criticalCorr Δ)
    (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hpair : PairAverageBound criticalCorr) (hratio : AverageRatioBound criticalCorr)
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hosc : OscillationBound criticalCoupling (cubeAverage criticalCorr)) :
    (∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ ≤ t₁ → ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧
      -- (1.2)
      (∀ t R : ℝ, t₀ ≤ |t| → |t| ≤ t₁ → 1 ≤ R →
        ∀ (x : Site) (a r : ℝ) (V U : Set Site) (E F : Set (Site → Bool)),
        1 ≤ a → a ≤ R → V.Nonempty → (∀ v ∈ V, dist v x ≤ a) →
        C * R ≤ r → (∀ u ∈ U, r ≤ dist u x) →
        MeasurableSet[cylinderEvents V] E → MeasurableSet[cylinderEvents U] F →
        0 < (criticalState (t / criticalScale R) : Measure (Site → Bool)).real E →
        0 < (criticalState (t / criticalScale R) : Measure (Site → Bool)).real F →
        0 < (criticalState (t / criticalScale R) : Measure (Site → Bool)).real (E ∩ F) ∧
        |Real.log ((criticalState (t / criticalScale R) : Measure (Site → Bool)).real (E ∩ F)
            / ((criticalState (t / criticalScale R) : Measure (Site → Bool)).real E
              * (criticalState (t / criticalScale R) : Measure (Site → Bool)).real F))|
          ≤ C * √(realAverage criticalCorr R / realAverage criticalCorr a)
            * Real.exp (-(c * r / R)) ∧
        ∀ (z : Site) (b : ℝ), 1 ≤ b → b ≤ R → (∀ u ∈ U, dist u z ≤ b) →
          |Real.log ((criticalState (t / criticalScale R) : Measure (Site → Bool)).real (E ∩ F)
              / ((criticalState (t / criticalScale R) : Measure (Site → Bool)).real E
                * (criticalState (t / criticalScale R) : Measure (Site → Bool)).real F))|
            ≤ C * √(realAverage criticalCorr R / realAverage criticalCorr a)
              * √(realAverage criticalCorr R / realAverage criticalCorr b)
              * Real.exp (-(c * r / R))) ∧
      -- (1.3)
      (∀ t R : ℝ, t₀ ≤ |t| → |t| ≤ t₁ → R₀ ≤ R → ∀ x : Site,
        c * realAverage criticalCorr (min (max 1 ‖x‖) R) * Real.exp (-(C * max 1 ‖x‖ / R))
            ≤ stateCov (t / criticalScale R) x ∧
          stateCov (t / criticalScale R) x
            ≤ C * realAverage criticalCorr (min (max 1 ‖x‖) R)
              * Real.exp (-(c * max 1 ‖x‖ / R))) ∧
      -- the inverse correlation length along an axis
      ∀ t R : ℝ, t₀ ≤ |t| → |t| ≤ t₁ → R₀ ≤ R →
        Tendsto (fun j : ℕ => -Real.log (stateCov (t / criticalScale R) (axisPoint j)) / j) atTop
          (𝓝 (latticeMass (t / criticalScale R))) ∧
        c / R ≤ latticeMass (t / criticalScale R) ∧ latticeMass (t / criticalScale R) ≤ C / R) ∧
    -- the exponent of the correlation length
    Tendsto (fun h : ℝ => Real.log (1 / latticeMass h) / Real.log |h|) (𝓝[≠] 0)
      (𝓝 (-(1 / yh Δ))) ∧
    -- the inverse length and the best decay rate converge to the gap
    ∃ m₁ : ℝ, 0 < m₁ ∧ ∀ t : ℝ, t ≠ 0 →
      HasMassGap (magneticLimit t) (|t| ^ (1 / yh Δ) * m₁) ∧
      Tendsto (fun R : ℝ => R * latticeMass (t / criticalScale R)) atTop
        (𝓝 (|t| ^ (1 / yh Δ) * m₁)) ∧
      Tendsto (fun R : ℝ => R * decayRate (t / criticalScale R)) atTop
        (𝓝 (|t| ^ (1 / yh Δ) * m₁)) := by
  have hin : CriticalInputs Δ := ⟨hlimit, hplus, hpair, hratio, hodds, hosc⟩
  have hbounds := pair_bounds hin (pair_decay hin)
  have hmass := axis_mass hin hbounds
  refine ⟨fun t₀ t₁ ht₀ ht => ?_, mass_exponent hin hmass, ?_⟩
  · obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := uniform_mixing hin ht₀ ht
    obtain ⟨c₂, C₂, R₂, hc₂, hC₂, h₂⟩ := hbounds t₀ t₁ ht₀ ht
    obtain ⟨c₃, C₃, R₃, hc₃, hC₃, h₃⟩ := hmass t₀ t₁ ht₀ ht
    set c := min c₁ (min c₂ c₃) with hc
    set C := max C₁ (max C₂ C₃) with hC
    have hc0 : 0 < c := lt_min hc₁ (lt_min hc₂ hc₃)
    have hC0 : 0 < C := lt_max_of_lt_left hC₁
    have hcc₁ : c ≤ c₁ := min_le_left _ _
    have hcc₂ : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hcc₃ : c ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
    have hCC₁ : C₁ ≤ C := le_max_left _ _
    have hCC₂ : C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hCC₃ : C₃ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨c, C, max 1 (max R₂ R₃), hc0, hC0, ?_, ?_, ?_⟩
    · intro t R h0 h1 hR x a r V U E F ha haR hne hV hr hU hE hF hPE hPF
      have hR0 : 0 < R := by linarith
      have hr1 : C₁ * R ≤ r := (mul_le_mul_of_nonneg_right hCC₁ hR0.le).trans hr
      have hr0 : 0 ≤ r := (mul_pos hC₁ hR0).le.trans hr1
      have hexp : Real.exp (-(c₁ * r / R)) ≤ Real.exp (-(c * r / R)) := by
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        gcongr
      obtain ⟨h4, h5, h6⟩ := h₁ t R h0 h1 hR x a r V U E F ha haR hne hV hr1 hU hE hF hPE hPF
      refine ⟨h4, h5.trans ?_, fun z b hb hbR hz => (h6 z b hb hbR hz).trans ?_⟩ <;> gcongr
    · intro t R h0 h1 hR x
      have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
      have hR0 : 0 < R := by linarith
      have hA := (realAverage_le criticalCoupling_nonneg (a := min (max 1 ‖x‖) R)
        (le_min (le_max_left _ _) hR1)).1
      have hA' : 0 < realAverage criticalCorr (min (max 1 ‖x‖) R) := hA
      have hn : 0 < max 1 ‖x‖ := lt_max_of_lt_left one_pos
      obtain ⟨h4, h5⟩ := h₂ t R h0 h1 (((le_max_left _ _).trans (le_max_right _ _)).trans hR) x
      constructor
      · refine le_trans ?_ h4
        have hexp : Real.exp (-(C * max 1 ‖x‖ / R)) ≤ Real.exp (-(C₂ * max 1 ‖x‖ / R)) := by
          refine Real.exp_le_exp.mpr (neg_le_neg ?_)
          gcongr
        gcongr
      · refine h5.trans ?_
        have hexp : Real.exp (-(c₂ * max 1 ‖x‖ / R)) ≤ Real.exp (-(c * max 1 ‖x‖ / R)) := by
          refine Real.exp_le_exp.mpr (neg_le_neg ?_)
          gcongr
        gcongr
    · intro t R h0 h1 hR
      have hR0 : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
      obtain ⟨h4, h5, h6⟩ := h₃ t R h0 h1 (((le_max_right _ _).trans (le_max_right _ _)).trans hR)
      exact ⟨h4, (div_le_div_of_nonneg_right hcc₃ hR0.le).trans h5,
        h6.trans (div_le_div_of_nonneg_right hCC₃ hR0.le)⟩
  · obtain ⟨m₁, hm₁, hgap⟩ := exists_mass_gap hin (law_convergence hin) (moment_convergence hin)
      (euclidean_invariance hin) (dilation hin) (spin_reversal hin) hbounds
    exact ⟨m₁, hm₁, fun t ht => ⟨hgap t ht, mass_limit hin ht (hgap t ht)⟩⟩

end IsingMag

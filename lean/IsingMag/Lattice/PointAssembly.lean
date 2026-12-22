-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.LatticeSumRule
public import IsingMag.Lattice.PointSumRule

/-!
# Proposition 8.1 from its parts

The density, the weighted convergence, the sums of cumulants and the integrals over cells give all
clauses of Proposition 8.1.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

variable {Δ : ℝ}

/-- Near every positive field the cumulants with one spin at the origin have a summable majorant. -/
def CumulantMajorant : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ h₀ : ℝ, 0 < h₀ → ∃ U ∈ 𝓝 h₀, ∃ b : (Fin j → Site) → ℝ, Summable b ∧
    ∀ h ∈ U, ∀ z : Fin j → Site,
      |jointCumulant (criticalState h : Measure (Site → Bool))
        fun i σ => spin (σ ((Fin.cons 0 z : Fin (j + 1) → Site) i))| ≤ b z

theorem cumulant_sum (hin : CriticalInputs Δ) (hmaj : CumulantMajorant) : CumulantSum := by
  intro k hk h hh
  obtain ⟨U, hU, b, hb, hle⟩ := hmaj k hk h hh
  have hsummable : Summable fun z : Fin k → Site =>
      jointCumulant (criticalState h : Measure (Site → Bool))
        fun (i : Fin (k + 1)) (σ : Site → Bool) => spin (σ ((Fin.cons 0 z : Fin (k + 1) → Site) i)) :=
    Summable.of_norm_bounded hb fun z => by
      rw [Real.norm_eq_abs]
      exact hle h (mem_of_mem_nhds hU) z
  rw [lattice_sum_rule hin.basic.1 k (fun j hj _ => hmaj j hj) hh]
  exact hsummable.hasSum

theorem latticePoint_zero (R : ℝ) : latticePoint R 0 = 0 := by
  funext i
  simp [latticePoint]

theorem latticeTuple_cons (R : ℝ) {k : ℕ} (y : Fin k → Space) :
    latticeTuple R (Fin.cons (0 : Space) y : Fin (k + 1) → Space)
      = (Fin.cons 0 (latticeTuple R y) : Fin (k + 1) → Site) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact latticePoint_zero R
  · rfl

theorem measurable_latticeTuple (R : ℝ) (k : ℕ) :
    Measurable (latticeTuple R : (Fin k → Space) → Fin k → Site) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun c => ?_
  change Measurable fun y : Fin k → Space => ⌊R * y i c⌋
  refine Int.measurable_floor.comp (measurable_const.mul ?_)
  fun_prop

/-- The integral of the limit is the limit of the scaled sums of cumulants. -/
theorem integral_eq_derivative (hsum : CumulantSum) (hcell : CellIntegral) {M t : ℝ} (ht : 0 < t)
    {k : ℕ} (hk : 1 ≤ k)
    (hder : Tendsto (fun R => iteratedDeriv k
        (fun t => bScale criticalScale R * stateMagnetization (t / criticalScale R)) t) atTop
      (𝓝 (iteratedDeriv k (fun t => M * t ^ pExp Δ) t)))
    {U : (Fin (k + 1) → Space) → ℝ} {c : ℝ} (hc : 0 < c)
    (hU : Integrable (fun y : Fin k → Space =>
      U (Fin.cons (0 : Space) y : Fin (k + 1) → Space) * Real.exp (c * ‖y‖)))
    (hlim : Tendsto (fun R : ℝ => ∫⁻ y : Fin k → Space, ENNReal.ofReal
      (|pointCumulant R t (Fin.cons (0 : Space) y : Fin (k + 1) → Space)
          - U (Fin.cons (0 : Space) y : Fin (k + 1) → Space)| * Real.exp (c * ‖y‖))) atTop (𝓝 0)) :
    ∫ y : Fin k → Space, U (Fin.cons (0 : Space) y : Fin (k + 1) → Space)
      = iteratedDeriv k (fun t => M * t ^ pExp Δ) t := by
  have heq : ∀ (R : ℝ) (y : Fin k → Space),
      pointCumulant R t (Fin.cons (0 : Space) y : Fin (k + 1) → Space)
        = scaledCumulant R t (Fin.cons 0 (latticeTuple R y) : Fin (k + 1) → Site) := fun R y => by
    rw [pointCumulant_eq, latticeTuple_cons]
  have hmeas : ∀ R : ℝ, AEStronglyMeasurable (fun y : Fin k → Space =>
      pointCumulant R t (Fin.cons (0 : Space) y : Fin (k + 1) → Space)) volume := fun R => by
    simp only [heq]
    exact ((Measurable.of_discrete (f := fun z : Fin k → Site =>
      scaledCumulant R t (Fin.cons 0 z : Fin (k + 1) → Site))).comp
        (measurable_latticeTuple R k)).aestronglyMeasurable
  have h1 := (integral_limit_of_weighted hc hU (Eventually.of_forall hmeas) hlim).2
  refine tendsto_nhds_unique (h1.congr' ?_) (tendsto_cumulant_sum hsum ht hk hder)
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hR0 : 0 < R := by linarith
  have hsummable : Summable fun z : Fin k → Site =>
      scaledCumulant R t (Fin.cons 0 z : Fin (k + 1) → Site) := by
    refine ((cumulant_sum_eq hsum hR ht hk).summable.mul_right (R ^ (3 * k))).congr fun z => ?_
    field_simp
  simp only [heq]
  exact hcell k R hR _ hsummable

/-- **Proposition 8.1**, from the results of its parts. -/
theorem point_limits_of (hin : CriticalInputs Δ) (hdens : PointDensity) (hweight : WeightedLimit)
    (hsum : CumulantSum) (hcell : CellIntegral) :
    ∃ M : ℝ, 0 < M ∧
      (∀ t : ℝ, 0 < t →
        Tendsto (fun R => bScale criticalScale R * stateMagnetization (t / criticalScale R)) atTop
          (𝓝 (M * t ^ pExp Δ))) ∧
      ∀ t : ℝ, 0 < t → ∀ k : ℕ, 1 ≤ k → ∃ U : (Fin (k + 1) → Space) → ℝ,
        ContinuousOn U {x | Function.Injective x} ∧
        TendstoLocallyUniformlyOn (fun (R : ℝ) (x : Fin (k + 1) → Space) => pointCumulant R t x) U
          atTop {x | Function.Injective x} ∧
        (∀ f : Fin (k + 1) → 𝓢(Space, ℝ),
          Integrable (fun x : Fin (k + 1) → Space => (∏ i, f i (x i)) * U x) ∧
          ∫ x : Fin (k + 1) → Space, (∏ i, f i (x i)) * U x
            = jointCumulant (magneticLimit t : Measure TemperedField)
                fun (i : Fin (k + 1)) (ω : TemperedField) => ω (f i)) ∧
        (∃ c : ℝ, 0 < c ∧
          Integrable (fun y : Fin k → Space =>
            U (Fin.cons (0 : Space) y : Fin (k + 1) → Space) * Real.exp (c * ‖y‖)) ∧
          Tendsto (fun R : ℝ => ∫⁻ y : Fin k → Space, ENNReal.ofReal
            (|pointCumulant R t (Fin.cons (0 : Space) y : Fin (k + 1) → Space)
                - U (Fin.cons (0 : Space) y : Fin (k + 1) → Space)| * Real.exp (c * ‖y‖)))
            atTop (𝓝 0)) ∧
        ∫ y : Fin k → Space, U (Fin.cons (0 : Space) y : Fin (k + 1) → Space)
          = iteratedDeriv k (fun t : ℝ => M * t ^ pExp Δ) t := by
  obtain ⟨M, hM, hmag, hder⟩ := exists_scaled_magnetization hin
  refine ⟨M, hM, hmag, fun t ht k hk => ?_⟩
  obtain ⟨U, hcont, hlim, hdensity⟩ := hdens t ht (k + 1) (by omega)
  obtain ⟨c, hc, hU, hL1⟩ := hweight t ht k hk U hlim
  exact ⟨U, hcont, hlim, hdensity, ⟨c, hc, hU, hL1⟩,
    integral_eq_derivative hsum hcell ht hk (hder t ht k) hc hU hL1⟩

end IsingMag

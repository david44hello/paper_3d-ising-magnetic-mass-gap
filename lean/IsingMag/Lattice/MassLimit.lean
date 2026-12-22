-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.MassUpper
public import IsingMag.Lattice.BlockCovariance
public import IsingMag.Lattice.PinnedRecursion
public import IsingMag.Lattice.TwoShells
public import IsingMag.Lattice.PairBounds
public import IsingMag.Lattice.GapTransport
public import IsingMag.Lattice.LimitLaw

/-!
# Proposition 6.1: the lattice mass in magnetic units

At a fixed `t ≠ 0` both `R` times the inverse correlation length along an axis and `R` times the best
rate of exponential decay in the Euclidean norm converge to the gap of the continuum field.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingMag

/-- The best rate of decay is at most the lattice mass. -/
theorem decayRate_set_le {h M : ℝ} (hpos : ∀ x : Site, 0 < stateCov h x)
    (hlim : Tendsto (fun j : ℕ => -Real.log (stateCov h (axisPoint j)) / j) atTop (𝓝 M)) {ν : ℝ}
    (hν : ∃ C : ℝ, ∀ x : Site, |stateCov h x| ≤ C * Real.exp (-ν * ‖scaled 1 x‖)) : ν ≤ M := by
  obtain ⟨C, hC⟩ := hν
  have hC0 : 0 < C := by
    have h1 := (hpos 0).trans_le ((le_abs_self _).trans (hC 0))
    exact pos_of_mul_pos_left h1 (Real.exp_pos _).le
  have hlog : Tendsto (fun j : ℕ => ν - Real.log C / j) atTop (𝓝 (ν - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [sub_zero] at hlog
  refine le_of_tendsto_of_tendsto hlog hlim ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 := (le_abs_self _).trans (hC (axisPoint j))
  have h2 : ‖scaled 1 (axisPoint j)‖ = j := siteNorm_axisPoint_nat j
  rw [h2] at h1
  have h3 := Real.log_le_log (hpos _) h1
  rw [Real.log_mul hC0.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
  rw [le_div_iff₀ hj0, sub_mul, div_mul_cancel₀ _ hj0.ne']
  linarith

/-- **Proposition 6.1**, for positive `t`. -/
theorem mass_limit_pos {Δ : ℝ} (hin : CriticalInputs Δ) {t : ℝ} (ht : 0 < t) {m : ℝ}
    (hgap : HasMassGap (magneticLimit t) m) :
    Tendsto (fun R : ℝ => R * latticeMass (t / criticalScale R)) atTop (𝓝 m) ∧
      Tendsto (fun R : ℝ => R * decayRate (t / criticalScale R)) atTop (𝓝 m) := by
  have habs : |t| = t := abs_of_pos ht
  have hbounds := pair_bounds hin (pair_decay hin)
  obtain ⟨c, C, R₀, hc, hC, hax⟩ := axis_mass hin hbounds t t ht le_rfl
  obtain ⟨c', C', R₁, hc', hC', hpair⟩ := hbounds t t ht le_rfl
  -- the gap is positive
  have hm : 0 < m := by
    refine hc.trans_le (le_of_forall_gt_imp_ge_of_dense fun ν hν => ?_)
    obtain ⟨R, h1, h2, h3⟩ := ((mass_le_gap hin ht hgap hν).and
      ((eventually_ge_atTop R₀).and (eventually_gt_atTop 0))).exists
    have h4 := (hax t R habs.ge habs.le h2).2.1
    rw [div_le_iff₀ h3, mul_comm] at h4
    exact h4.trans h1
  obtain ⟨lam, hlam, hpinned⟩ := exists_pinned_decay hin ht hm fun lam h0 h1 =>
    block_decay hin ht hm hgap h0 h1
  -- for large `R` the two rates are ordered
  have horder : ∀ᶠ R : ℝ in atTop, 0 < R ∧
      BddAbove {ν : ℝ | 0 ≤ ν ∧ ∃ C : ℝ, ∀ x : Site,
        |stateCov (t / criticalScale R) x| ≤ C * Real.exp (-ν * ‖scaled 1 x‖)} ∧
      decayRate (t / criticalScale R) ≤ latticeMass (t / criticalScale R) := by
    filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop R₁, eventually_ge_atTop 1]
      with R h0 h1 h2
    have hR0 : (0 : ℝ) < R := by linarith
    have hpos : ∀ x : Site, 0 < stateCov (t / criticalScale R) x := fun x => by
      refine lt_of_lt_of_le ?_ (hpair t R habs.ge habs.le h1 x).1
      have := (realAverage_le criticalCoupling_nonneg (a := min (max 1 ‖x‖) R)
        (le_min (le_max_left _ _) h2)).1
      have h3 : 0 < realAverage criticalCorr (min (max 1 ‖x‖) R) := this
      positivity
    have hub : ∀ ν ∈ {ν : ℝ | 0 ≤ ν ∧ ∃ C : ℝ, ∀ x : Site,
        |stateCov (t / criticalScale R) x| ≤ C * Real.exp (-ν * ‖scaled 1 x‖)},
        ν ≤ latticeMass (t / criticalScale R) := fun ν hν =>
      decayRate_set_le hpos (hax t R habs.ge habs.le h0).1 hν.2
    have hmass0 : 0 ≤ latticeMass (t / criticalScale R) :=
      (div_pos hc hR0).le.trans (hax t R habs.ge habs.le h0).2.1
    exact ⟨hR0, ⟨_, hub⟩, Real.sSup_le hub hmass0⟩
  have hlower : ∀ ν, ν < m → ∀ᶠ R : ℝ in atTop, ν < R * decayRate (t / criticalScale R) := by
    intro ν hν
    obtain ⟨ν', h1, h2⟩ := exists_between (max_lt hν hm)
    have h0 : 0 < ν' := (le_max_right _ _).trans_lt h1
    filter_upwards [rate_below hin ht hm hlam hpinned h0 h2, horder] with R hR hord
    obtain ⟨hR0, hbdd, -⟩ := hord
    obtain ⟨C, hC⟩ := hR
    have hmem : ν' / R ≤ decayRate (t / criticalScale R) := by
      refine le_csSup hbdd ⟨(div_pos h0 hR0).le, C, fun x => (hC x).trans (le_of_eq ?_)⟩
      congr 2
      change -(ν' * ‖scaled 1 x‖ / R) = -(ν' / R) * ‖scaled 1 x‖
      ring
    rw [div_le_iff₀ hR0, mul_comm] at hmem
    exact ((le_max_left _ _).trans_lt h1).trans_le hmem
  have hupper : ∀ ν, m < ν → ∀ᶠ R : ℝ in atTop, R * latticeMass (t / criticalScale R) < ν := by
    intro ν hν
    obtain ⟨ν', h1, h2⟩ := exists_between hν
    exact (mass_le_gap hin ht hgap h1).mono fun R hR => hR.trans_lt h2
  have hle : ∀ᶠ R : ℝ in atTop,
      R * decayRate (t / criticalScale R) ≤ R * latticeMass (t / criticalScale R) :=
    horder.mono fun R hR => mul_le_mul_of_nonneg_left hR.2.2 hR.1.le
  refine ⟨tendsto_order.mpr ⟨fun ν hν => ?_, hupper⟩, tendsto_order.mpr ⟨hlower, fun ν hν => ?_⟩⟩
  · filter_upwards [hlower ν hν, hle] with R h1 h2 using h1.trans_le h2
  · filter_upwards [hupper ν hν, hle] with R h1 h2 using h2.trans_lt h1

/-- **Proposition 6.1.** -/
theorem mass_limit {Δ : ℝ} (hin : CriticalInputs Δ) {t : ℝ} (ht : t ≠ 0) {m : ℝ}
    (hgap : HasMassGap (magneticLimit t) m) :
    Tendsto (fun R : ℝ => R * latticeMass (t / criticalScale R)) atTop (𝓝 m) ∧
      Tendsto (fun R : ℝ => R * decayRate (t / criticalScale R)) atTop (𝓝 m) := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have h1 := mass_limit_pos hin (neg_pos.mpr hneg) (HasMassGap.reverse (spin_reversal hin t) hgap)
    have hplus := hin.basic.1
    simp only [neg_div, latticeMass_neg hplus, decayRate_neg hplus] at h1
    exact h1
  · exact mass_limit_pos hin hpos hgap

end IsingMag

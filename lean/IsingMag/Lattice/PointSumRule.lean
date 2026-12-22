-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PointSteps
public import IsingMag.Lattice.Consistency
public import IsingMag.Lattice.EquationOfState

/-!
# The limit of the sums of cumulants

* `exists_scaled_magnetization`: the amplitude `M` of Theorem 1.3 with the magnetization of the
  infinite-volume state, and the limits of all derivatives.
* `tendsto_cumulant_sum`: if the derivatives of the magnetization are sums of cumulants, then the
  scaled sums `R ^ (-3 k) ∑ b_R ^ (k + 1) cum(σ_0, σ_{z_1}, …, σ_{z_k})` converge to the derivative of
  order `k` of `M t ^ p`.
* `integral_limit_of_weighted`: convergence in `L¹` with an exponential weight gives the convergence of
  the integrals.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

variable {Δ : ℝ}

/-- The derivatives of a function with a rescaled argument, without any smoothness. -/
theorem iteratedDeriv_comp_mul (f : ℝ → ℝ) (c : ℝ) (k : ℕ) :
    iteratedDeriv k (fun t => f (c * t)) = fun t => c ^ k * iteratedDeriv k f (c * t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    funext t
    rw [iteratedDeriv_succ, ih, deriv_const_mul_field, iteratedDeriv_succ]
    have h := deriv_comp_mul_left c (iteratedDeriv k f) t
    rw [h, smul_eq_mul]
    ring

/-- The scaled magnetization of the infinite-volume state converges with all derivatives. -/
theorem exists_scaled_magnetization (hin : CriticalInputs Δ) :
    ∃ M : ℝ, 0 < M ∧
      (∀ t : ℝ, 0 < t →
        Tendsto (fun R => bScale criticalScale R * stateMagnetization (t / criticalScale R)) atTop
          (𝓝 (M * t ^ pExp Δ))) ∧
      ∀ t : ℝ, 0 < t → ∀ k : ℕ,
        Tendsto (fun R => iteratedDeriv k
            (fun t => bScale criticalScale R * stateMagnetization (t / criticalScale R)) t) atTop
          (𝓝 (iteratedDeriv k (fun t => M * t ^ pExp Δ) t)) := by
  obtain ⟨P, m, μ, M, hM, -, hm, -, hall, -⟩ :=
    equation_of_state_at criticalCoupling_nonneg Δ hin.limit.toZeroFieldMoments hin.plus
  have hmag : m = stateMagnetization := funext fun h => by
    have h1 := hm h (fun _ _ => 0) fun _ _ => by simp
    refine tendsto_nhds_unique (h1.congr fun n => ?_) (tendsto_boxMean_stateMagnetization hin h)
    simp [boundaryField]
  subst hmag
  have hlim : ∀ t : ℝ, 0 < t → ∀ k : ℕ, Tendsto (fun R => iteratedDeriv k
      (fun t => bScale criticalScale R * stateMagnetization (t / criticalScale R)) t) atTop
      (𝓝 (iteratedDeriv k (fun t => M * t ^ pExp Δ) t)) := fun t ht k =>
    (hall k).1.tendsto_at (mem_Ioi.mpr ht)
  refine ⟨M, hM, fun t ht => ?_, hlim⟩
  have h := hlim t ht 0
  simpa only [iteratedDeriv_zero] using h

/-- The scaled sums of cumulants are derivatives of the scaled magnetization. -/
theorem cumulant_sum_eq (hsum : CumulantSum) {R t : ℝ} (hR : 1 ≤ R) (ht : 0 < t) {k : ℕ}
    (hk : 1 ≤ k) :
    HasSum (fun z : Fin k → Site => scaledCumulant R t (Fin.cons 0 z : Fin (k + 1) → Site)
        / R ^ (3 * k))
      (iteratedDeriv k
        (fun t => bScale criticalScale R * stateMagnetization (t / criticalScale R)) t) := by
  have hR0 : 0 < R := by linarith
  have hs : 0 < criticalScale R := blockScale_pos criticalCoupling_nonneg hR
  have h1 := (hsum k hk (t / criticalScale R) (by positivity)).mul_left
    (bScale criticalScale R ^ (k + 1) / R ^ (3 * k))
  have h2 : iteratedDeriv k
      (fun t => bScale criticalScale R * stateMagnetization (t / criticalScale R)) t
        = bScale criticalScale R ^ (k + 1) / R ^ (3 * k)
          * iteratedDeriv k stateMagnetization (t / criticalScale R) := by
    have h3 : (fun t => bScale criticalScale R * stateMagnetization (t / criticalScale R))
        = fun t => (fun u => bScale criticalScale R * stateMagnetization u)
          ((criticalScale R)⁻¹ * t) := by
      funext u
      rw [div_eq_inv_mul]
    have h4 : iteratedDeriv k (fun u => bScale criticalScale R * stateMagnetization u)
        = fun u => bScale criticalScale R * iteratedDeriv k stateMagnetization u := by
      funext u
      exact iteratedDeriv_const_mul_field _ _
    have h5 := congrFun (iteratedDeriv_comp_mul
      (fun u => bScale criticalScale R * stateMagnetization u) (criticalScale R)⁻¹ k) t
    rw [h3]
    refine h5.trans ?_
    rw [h4]
    beta_reduce
    rw [← div_eq_inv_mul t]
    generalize iteratedDeriv k stateMagnetization (t / criticalScale R) = x
    have hb : bScale criticalScale R = R ^ 3 / criticalScale R := rfl
    rw [hb, pow_mul, inv_pow, div_pow, pow_succ (R ^ 3) k, pow_succ (criticalScale R) k]
    field_simp
  rw [h2]
  refine h1.congr_fun fun z => ?_
  rw [scaledCumulant]
  ring

theorem tendsto_cumulant_sum (hsum : CumulantSum) {M : ℝ} {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 1 ≤ k)
    (hlim : Tendsto (fun R => iteratedDeriv k
        (fun t => bScale criticalScale R * stateMagnetization (t / criticalScale R)) t) atTop
      (𝓝 (iteratedDeriv k (fun t => M * t ^ pExp Δ) t))) :
    Tendsto (fun R : ℝ => (∑' z : Fin k → Site,
        scaledCumulant R t (Fin.cons 0 z : Fin (k + 1) → Site)) / R ^ (3 * k)) atTop
      (𝓝 (iteratedDeriv k (fun t => M * t ^ pExp Δ) t)) := by
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun R hR => ?_)
  beta_reduce
  rw [← tsum_div_const]
  exact (cumulant_sum_eq hsum hR ht hk).tsum_eq.symm

/-- Convergence in `L¹` with the weight `exp (c |y|)` gives convergence of the integrals. -/
theorem integral_limit_of_weighted {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {ν : Measure X} {V : ℝ → X → ℝ} {U : X → ℝ} {c : ℝ}
    (hc : 0 < c) (hU : Integrable (fun y => U y * Real.exp (c * ‖y‖)) ν)
    (hmeas : ∀ᶠ R in atTop, AEStronglyMeasurable (V R) ν)
    (hlim : Tendsto (fun R => ∫⁻ y, ENNReal.ofReal (|V R y - U y| * Real.exp (c * ‖y‖)) ∂ν) atTop
      (𝓝 0)) :
    Integrable U ν ∧ Tendsto (fun R => ∫ y, V R y ∂ν) atTop (𝓝 (∫ y, U y ∂ν)) := by
  have hone : ∀ y : X, 1 ≤ Real.exp (c * ‖y‖) := fun y => Real.one_le_exp (by positivity)
  have hUmeas : AEStronglyMeasurable U ν := by
    have hcont : Continuous fun y : X => Real.exp (-(c * ‖y‖)) := by fun_prop
    refine (hU.aestronglyMeasurable.mul hcont.aestronglyMeasurable).congr
      (Eventually.of_forall fun y => ?_)
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hUint : Integrable U ν := hU.mono hUmeas (Eventually.of_forall fun y => by
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos (c * ‖y‖)).le]
    exact le_mul_of_one_le_right (norm_nonneg _) (hone y))
  have hle : ∀ R, ∫⁻ y, ‖V R y - U y‖ₑ ∂ν
      ≤ ∫⁻ y, ENNReal.ofReal (|V R y - U y| * Real.exp (c * ‖y‖)) ∂ν := fun R =>
    lintegral_mono fun y => by
      rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (abs_nonneg _) (hone y))
  have hzero : Tendsto (fun R => ∫⁻ y, ‖V R y - U y‖ₑ ∂ν) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hle
  have hVint : ∀ᶠ R in atTop, Integrable (V R) ν := by
    filter_upwards [hmeas, hzero.eventually (gt_mem_nhds zero_lt_one)] with R hR hR1
    have h1 : Integrable (fun y => V R y - U y) ν := ⟨hR.sub hUmeas, hR1.trans ENNReal.one_lt_top⟩
    exact (h1.add hUint).congr (Eventually.of_forall fun y => by simp)
  exact ⟨hUint, tendsto_integral_of_L1 U hUmeas hVint hzero⟩

end IsingMag

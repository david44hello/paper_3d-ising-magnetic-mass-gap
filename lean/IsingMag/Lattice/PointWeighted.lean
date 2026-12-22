-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PointMajorant
public import IsingMag.Lattice.CellIntegral

/-!
# Convergence in `L¹` with an exponential weight

With the first point at the origin the scaled cumulants decay exponentially in the largest distance.
Together with the pairing weight this gives one integrable majorant for all `R ≥ R₀`, also after
multiplication with a small exponential.  So a limit at distinct points is a limit in `L¹` with this
weight.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Function

namespace IsingMag

theorem integrable_exp_neg_norm {a : ℝ} (ha : 0 < a) :
    Integrable fun x : Space => Real.exp (-(a * ‖x‖)) := by
  have hD : 0 < 1 + 4 / a := by positivity
  refine (decay_integrable.div_const ((1 + 4 / a) ^ (-(4 : ℝ)))).mono' ?_
    (Eventually.of_forall fun x => ?_)
  · have hc : Continuous fun x : Space => Real.exp (-(a * ‖x‖)) := by fun_prop
    exact hc.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : (1 + ‖x‖) / (1 + 4 / a) ≤ Real.exp (a * ‖x‖ / 4) := by
      rw [div_le_iff₀ hD]
      have h2 := Real.add_one_le_exp (a * ‖x‖ / 4)
      have h3 : 1 + ‖x‖ ≤ (a * ‖x‖ / 4 + 1) * (1 + 4 / a) := by
        have h4 : (a * ‖x‖ / 4 + 1) * (1 + 4 / a) = a * ‖x‖ / 4 + ‖x‖ + 1 + 4 / a := by
          field_simp
          ring
        rw [h4]
        have h5 : 0 ≤ a * ‖x‖ / 4 := by positivity
        have h6 : 0 ≤ 4 / a := by positivity
        linarith
      exact h3.trans (mul_le_mul_of_nonneg_right h2 hD.le)
    have h2 := Real.rpow_le_rpow_of_nonpos (z := -(4 : ℝ)) (by positivity) h1 (by norm_num)
    rw [← Real.exp_mul, Real.div_rpow (by positivity) hD.le] at h2
    have h3 : a * ‖x‖ / 4 * -(4 : ℝ) = -(a * ‖x‖) := by ring
    rw [h3] at h2
    exact h2

/-- **The majorant with the first point at the origin.** -/
theorem exists_weighted_bound (hdecay : CumulantDecay) {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 1 ≤ k) :
    ∃ c a D R₀ : ℝ, 0 < c ∧ 0 < a ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ y : Fin k → Space,
      Injective (Fin.cons (0 : Space) y : Fin (k + 1) → Space) →
      |pointCumulant R t (Fin.cons (0 : Space) y : Fin (k + 1) → Space)| * Real.exp (c * ‖y‖)
        ≤ D * ((∏ i, Real.exp (-(a * ‖y i‖)))
          * spacePairing (Fin.cons (0 : Space) y : Fin (k + 1) → Space)) := by
  obtain ⟨c, C, R₀, hc, hC, hR₀, hbound⟩ := hdecay t ht (k + 1)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨c / 4, c / (4 * k), C * Real.exp c * 3 ^ (k + 1), R₀, by positivity, by positivity, hR₀,
    fun R hR y hy => ?_⟩
  have hR1 : 1 ≤ R := hR₀.trans hR
  have hR0 : 0 < R := by linarith
  -- the farthest point
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => ‖y j‖
  have hyj : ‖y‖ ≤ ‖y j‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hj
  set z := latticeTuple R (Fin.cons (0 : Space) y : Fin (k + 1) → Space) with hz
  have hdist : ‖y‖ / 2 - 1 ≤ ‖z j.succ - z 0‖ / R := by
    have h1 := norm_sub_le_latticePoint hR0 (y j) 0
    have h2 : z j.succ - z 0 = latticePoint R (y j) - latticePoint R 0 := rfl
    rw [sub_zero, ← h2, add_div] at h1
    have h3 : 1 / R ≤ 1 := by rw [div_le_one hR0]; exact hR1
    linarith
  have hexp : Real.exp (-(c * ‖z j.succ - z 0‖ / R)) * Real.exp (c / 4 * ‖y‖)
      ≤ Real.exp c * ∏ i, Real.exp (-(c / (4 * k) * ‖y i‖)) := by
    rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : ∑ i, c / (4 * k) * ‖y i‖ ≤ c / 4 * ‖y‖ := by
      calc ∑ i, c / (4 * k) * ‖y i‖ ≤ ∑ _i : Fin k, c / (4 * k) * ‖y‖ :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (norm_le_pi_norm y i)
              (by positivity)
        _ = c / 4 * ‖y‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
    have h2 := mul_le_mul_of_nonneg_left hdist hc.le
    rw [Finset.sum_neg_distrib, mul_div_assoc]
    linarith
  have hpw : pairingWeight R z Finset.univ
      ≤ 3 ^ (k + 1) * spacePairing (Fin.cons (0 : Space) y : Fin (k + 1) → Space) := by
    have h1 := pairingWeight_floor_le hR0 hy
    rw [Fintype.card_fin] at h1
    exact h1
  have hpw0 : 0 ≤ pairingWeight R z Finset.univ :=
    pairingSum_nonneg (fun _ _ => zero_le_one.trans (one_le_pairWeight hR0.le _))
      (fun _ => zero_le_one) _
  rw [pointCumulant_eq]
  calc |scaledCumulant R t z| * Real.exp (c / 4 * ‖y‖)
      ≤ C * Real.exp (-(c * ‖z j.succ - z 0‖ / R)) * pairingWeight R z Finset.univ
          * Real.exp (c / 4 * ‖y‖) :=
        mul_le_mul_of_nonneg_right (hbound R hR z j.succ 0) (Real.exp_pos _).le
    _ = C * (Real.exp (-(c * ‖z j.succ - z 0‖ / R)) * Real.exp (c / 4 * ‖y‖))
          * pairingWeight R z Finset.univ := by ring
    _ ≤ C * (Real.exp c * ∏ i, Real.exp (-(c / (4 * k) * ‖y i‖)))
          * (3 ^ (k + 1) * spacePairing (Fin.cons (0 : Space) y : Fin (k + 1) → Space)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hexp hC.le) hpw hpw0 ?_
        have h1 : 0 ≤ ∏ i, Real.exp (-(c / (4 * k) * ‖y i‖)) :=
          Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
        positivity
    _ = _ := by ring

theorem measurable_pointCumulant_cons (R t : ℝ) (k : ℕ) : Measurable fun y : Fin k → Space =>
    pointCumulant R t (Fin.cons (0 : Space) y : Fin (k + 1) → Space) := by
  have h1 : Measurable fun x : Fin (k + 1) → Space => latticeTuple R x :=
    measurable_pi_iff.mpr fun i => (measurable_latticePoint R).comp (measurable_pi_apply i)
  exact ((Measurable.of_discrete (f := fun z : Fin (k + 1) → Site => scaledCumulant R t z)).comp
    h1).comp (measurable_cons_zero k)

/-- **Convergence in `L¹` with an exponential weight**, from the decay of the cumulants. -/
theorem weighted_limit (hdecay : CumulantDecay) : WeightedLimit := by
  intro t ht k hk U hU
  obtain ⟨c, a, D, R₀, hc, ha, hR₀, hbound⟩ := exists_weighted_bound hdecay ht hk
  refine ⟨c, hc, ?_⟩
  let V : ℝ → (Fin k → Space) → ℝ := fun R y =>
    pointCumulant R t (Fin.cons (0 : Space) y : Fin (k + 1) → Space)
  let W : (Fin k → Space) → ℝ := fun y => U (Fin.cons (0 : Space) y : Fin (k + 1) → Space)
  let G : (Fin k → Space) → ℝ := fun y => D * ((∏ i, Real.exp (-(a * ‖y i‖)))
    * spacePairing (Fin.cons (0 : Space) y : Fin (k + 1) → Space))
  have hG : Integrable G :=
    (integrable_weighted_pairing_cons (ρ := fun x => Real.exp (-(a * ‖x‖)))
      (by fun_prop) (fun x => (Real.exp_pos _).le)
      (fun x => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      (integrable_exp_neg_norm ha) (by simp)).const_mul D
  have hae := ae_injective_cons k
  have hVW : ∀ y : Fin k → Space, Injective (Fin.cons (0 : Space) y : Fin (k + 1) → Space) →
      Tendsto (fun R => V R y) atTop (𝓝 (W y)) := fun y hy => hU.tendsto_at hy
  have hWmeas : AEStronglyMeasurable W volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun R => (measurable_pointCumulant_cons R t k).aestronglyMeasurable) (hae.mono hVW)
  have hexpm : Continuous fun y : Fin k → Space => Real.exp (c * ‖y‖) := by fun_prop
  have hVG : ∀ R : ℝ, R₀ ≤ R → ∀ y : Fin k → Space,
      Injective (Fin.cons (0 : Space) y : Fin (k + 1) → Space) →
        |V R y| * Real.exp (c * ‖y‖) ≤ G y := hbound
  have hWG : ∀ y : Fin k → Space, Injective (Fin.cons (0 : Space) y : Fin (k + 1) → Space) →
      |W y| * Real.exp (c * ‖y‖) ≤ G y := fun y hy =>
    le_of_tendsto ((hVW y hy).abs.mul_const _)
      ((eventually_ge_atTop R₀).mono fun R hR => hVG R hR y hy)
  constructor
  · refine hG.mono' (hWmeas.mul hexpm.aestronglyMeasurable) (hae.mono fun y hy => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hWG y hy
  · have h := tendsto_lintegral_filter_of_dominated_convergence' (μ := volume) (l := atTop)
      (F := fun (R : ℝ) (y : Fin k → Space) =>
        ENNReal.ofReal (|V R y - W y| * Real.exp (c * ‖y‖)))
      (f := fun _ => 0) (fun y => ENNReal.ofReal (2 * G y))
      (Eventually.of_forall fun R => ?_) ?_ (hG.const_mul 2).lintegral_lt_top.ne ?_
    · simpa only [lintegral_zero] using h
    · have h1 : AEStronglyMeasurable (fun y => |V R y - W y| * Real.exp (c * ‖y‖)) volume :=
        (((measurable_pointCumulant_cons R t k).aestronglyMeasurable.sub hWmeas).norm).mul
          hexpm.aestronglyMeasurable
      exact h1.aemeasurable.ennreal_ofReal
    · filter_upwards [eventually_ge_atTop R₀] with R hR
      filter_upwards [hae] with y hy
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := mul_le_mul_of_nonneg_right (abs_sub (V R y) (W y)) (Real.exp_pos (c * ‖y‖)).le
      have h2 := hVG R hR y hy
      have h3 := hWG y hy
      rw [add_mul] at h1
      linarith
    · filter_upwards [hae] with y hy
      have h1 : Tendsto (fun R => |V R y - W y| * Real.exp (c * ‖y‖)) atTop (𝓝 0) := by
        have h2 := (((hVW y hy).sub_const (W y)).abs).mul_const (Real.exp (c * ‖y‖))
        simpa using h2
      simpa using ENNReal.tendsto_ofReal h1

end IsingMag

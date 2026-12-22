-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PairEstimates
public import IsingMag.Lattice.PlaneReflection
import IsingMag.Proofs.Sequences

/-!
# The lower bound for the pair covariance at all distances

Log convexity of the even terms of `j ↦ K_h(j e₁)` continues the lower bound at distances of order
`R` to all larger distances.  The comparison of neighbours gives the odd terms, and the diagonal
reflections give all other sites.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β ε K Δ : ℝ}

theorem norm_axisPoint (j : ℕ) : ‖axisPoint j‖ = j := by
  rw [axisPoint, Pi.norm_single, Int.norm_natCast]

theorem siteLength_axisPoint (j : ℕ) : siteLength (axisPoint j) = max 1 (j : ℝ) := by
  rw [siteLength, norm_axisPoint]

theorem axisPoint_zero : axisPoint 0 = 0 := by simp [axisPoint]

/-- The scale is at least one. -/
theorem one_le_blockScale (hβ : 0 ≤ β) {R : ℝ} (hR : 1 ≤ R) : 1 ≤ blockScale (stateCorr β) R := by
  have h := one_le_pairSum hβ hR
  rw [← blockScale_sq hβ hR] at h
  nlinarith [blockScale_pos hβ hR]

/-- The pair function vanishes at zero coupling, so the bounds for the averages need `β > 0`. -/
theorem AvgBounds.coupling_pos (hA : AvgBounds β ε K) (hβ : 0 ≤ β) : 0 < β := by
  refine lt_of_le_of_ne hβ fun h0 => ?_
  subst h0
  have h1 := hA.le_pair (axisPoint 1) 1 le_rfl (norm_axisPoint 1)
  have h2 : stateCorr 0 2 ![0, axisPoint 1] = 0 := by
    refine tendsto_nhds_unique (tendsto_boxCorr le_rfl _) (tendsto_const_nhds.congr' ?_)
    obtain ⟨N, hN⟩ := exists_cube ![0, axisPoint 1]
    filter_upwards [eventually_ge_atTop N] with n hn
    have h0 : (0 : Site) ∈ cube n := hN n hn 0
    have hx : axisPoint 1 ∈ cube n := hN n hn 1
    let J : cube n → cube n → ℝ := fun u v => coupling 0 u v
    have hJ : ∀ u v, J u v = 0 := fun u v => by simp [J, coupling]
    let a : cube n := ⟨0, h0⟩
    let b : cube n := ⟨axisPoint 1, hx⟩
    have hab : a ≠ b := fun e => axisPoint_ne_zero 0 (congrArg Subtype.val e).symm
    have hw := isSpinWeight_weight J (fun u v => (hJ u v).ge) fun _ => 0
    have hcorr : boxCorr 0 (cube n) ![0, axisPoint 1]
        = gibbsMean J (fun _ => 0) fun σ => spin (σ a) * spin (σ b) := by
      change gibbsMean J (fun _ => 0)
        (fun σ => ∏ i, spin (extend (cube n) σ ((![0, axisPoint 1] : Fin 2 → Site) i))) = _
      refine congrArg _ (funext fun σ => ?_)
      rw [Fin.prod_univ_two]
      change spin (extend (cube n) σ 0) * spin (extend (cube n) σ (axisPoint 1)) = _
      simp only [extend, h0, hx, dite_true, a, b]
    rw [hcorr, ← pinMean_empty J _ fun _ => true,
      pinMean_mul_tower hw (Set.empty_subset {v | ¬ v = b}) _
        (φ := fun σ => spin (σ a)) (fun σ τ h => by rw [h a hab])]
    have hzero : ∀ σ : cube n → Bool, pinMean (weight J fun _ => 0) {v | ¬ v = b} σ
        (fun σ => spin (σ b)) = 0 := fun σ => by
      rw [pinMean_site J (fun u v => by rw [hJ, hJ]) (fun u => hJ u u)]
      simp only [hJ, zero_mul, Finset.sum_const_zero, add_zero, Real.tanh_zero]
    simp only [hzero, mul_zero]
    exact (pinMean_const hw _ _ 0).symm
  rw [h2, mul_zero] at h1
  exact absurd h1 (not_le.mpr (avg_pos le_rfl le_rfl))

section Axis

variable (hβ : 0 < β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- The covariances along the axis are positive if the variance is. -/
theorem pairCov_axis_pos {h : ℝ} (h0 : 0 < pairCov β h 0) (j : ℕ) :
    0 < pairCov β h (axisPoint j) := by
  induction j with
  | zero => rwa [axisPoint_zero]
  | succ j ih =>
    exact (mul_pos (neighbourConst_pos hβ _) ih).trans_le
      (pairCov_axis_succ hβ.le hplus (le_refl |h|) j)

end Axis

/-- **The lower bound along the axis.** -/
theorem exists_axis_lower (hβ : 0 ≤ β) (hA : AvgBounds β ε K)
    (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplusb : PlusBoundaryBound (stateCorr β) (plusMean β)) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ R₀ ∧ ∀ R t : ℝ, R₀ ≤ R → 0 ≤ t → t ≤ t₁ → ∀ j : ℕ,
      c * ravg β R * Real.exp (-(C * j / R))
        ≤ pairCov β (t / blockScale (stateCorr β) R) (axisPoint j) := by
  have hplus := tendsto_plusMean hβ hmom hplusb
  have hβ0 := hA.coupling_pos hβ
  have hK1 := hA.one_le
  have hK := hA.K_pos hβ
  obtain ⟨μ, hμ0, hμ1, hshort⟩ := exists_short_lower hβ hA hmom hplusb ht₁
  set c₁ : ℝ := (54 * K)⁻¹ with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  -- the ratio of two terms at distances `4 l` and `2 l`
  set q : ℝ := c₁ / (1024 * K ^ 3) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by
    have h1 : c₁ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h2 : 1 ≤ K ^ 3 := one_le_pow₀ hK1
    rw [hq, div_le_one (by positivity)]
    linarith
  set κ : ℝ := -Real.log q with hκ
  have hκ0 : 0 ≤ κ := neg_nonneg.mpr (Real.log_nonpos hq0.le hq1)
  set c₂ : ℝ := neighbourConst β (t₁ + 6 * β) with hc₂
  have hc₂0 : 0 < c₂ := neighbourConst_pos hβ0 _
  have hc₂1 : c₂ ≤ 1 := neighbourConst_le_one hβ (by linarith)
  refine ⟨c₂ * (c₁ / (16 * K)), 8 * κ / μ + 1, 8 / μ, by positivity, by positivity, ?_, ?_⟩
  · rw [le_div_iff₀ hμ0]
    linarith
  intro R t hR ht0 ht
  have hμR : 8 ≤ μ * R := by rwa [div_le_iff₀ hμ0, mul_comm] at hR
  have hR0 : 0 < R := by
    by_contra h
    push Not at h
    nlinarith
  have hR1 : 1 ≤ R := by nlinarith
  have hs1 := one_le_blockScale hβ hR1
  set h := t / blockScale (stateCorr β) R with hh
  have hh0 : 0 ≤ h := div_nonneg ht0 (by linarith)
  have hh1 : |h| ≤ t₁ := by
    rw [abs_of_nonneg hh0]
    exact (div_le_self ht0 hs1).trans ht
  have hB := ravg_pos hβ hR1
  have hS : ∀ x : Site, siteLength x ≤ μ * R → c₁ * ravg β (siteLength x) ≤ pairCov β h x :=
    hshort R t hR1 ht0 ht
  have hvar : 0 < pairCov β h 0 := by
    refine lt_of_lt_of_le ?_ (hS 0 (by rw [siteLength_zero]; linarith))
    exact mul_pos hc₁0 (ravg_pos hβ (one_le_siteLength 0))
  have hpos := pairCov_axis_pos hβ0 hplus hvar
  -- the natural number `l` of order `R`
  set l : ℕ := ⌊μ * R / 4⌋₊ with hl
  have hl4 : (l : ℝ) ≤ μ * R / 4 := Nat.floor_le (by linarith)
  have hl8 : μ * R / 8 ≤ l := by
    have := floor_ge_half (show 1 ≤ μ * R / 4 by linarith)
    linarith
  have hl0 : (0 : ℝ) < l := by linarith
  have hl1 : 1 ≤ l := by exact_mod_cast hl0
  have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hlR : 4 * (l : ℝ) ≤ R := by nlinarith
  -- the lower bound for terms up to `4 l`
  have hnear : ∀ i : ℕ, i ≤ 4 * l → c₁ / (16 * K) * ravg β R ≤ pairCov β h (axisPoint i) := by
    intro i hi
    have hi' : (i : ℝ) ≤ 4 * l := by exact_mod_cast hi
    have hlen : siteLength (axisPoint i) ≤ μ * R := by
      rw [siteLength_axisPoint]
      exact max_le (by linarith) (by linarith)
    have hlenR : siteLength (axisPoint i) ≤ R := hlen.trans (mul_le_of_le_one_left hR0.le hμ1)
    refine le_trans ?_ (hS _ hlen)
    have h1 := hA.ravg_le hβ (one_le_siteLength (axisPoint i)) hlenR
    calc c₁ / (16 * K) * ravg β R
        ≤ c₁ / (16 * K) * (16 * K * ravg β (siteLength (axisPoint i))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = c₁ * ravg β (siteLength (axisPoint i)) := by field_simp
  -- the even terms
  have heven : ∀ i : ℕ, c₁ / (16 * K) * ravg β R * Real.exp (-(8 * κ / μ * i / R))
      ≤ pairCov β h (axisPoint (2 * i)) := by
    intro i
    rcases le_total i (2 * l) with hi | hi
    · refine le_trans ?_ (hnear (2 * i) (by omega))
      refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
      exact neg_nonpos.mpr (by positivity)
    · have hseq := sec4_logconvex_lower_proof (fun i => pairCov β h (axisPoint (2 * i)))
        (fun i => hpos _) (fun j hj => by
          obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          exact pairCov_axis_sq_le hβ hplus h k) l i hl1 hi
      refine le_trans ?_ hseq
      -- the ratio
      have h4l : ravg β (4 * (l : ℝ)) * c₁ ≤ pairCov β h (axisPoint (2 * (2 * l))) := by
        have h1 : siteLength (axisPoint (2 * (2 * l))) = 4 * (l : ℝ) := by
          rw [siteLength_axisPoint]
          push_cast
          rw [max_eq_right (by linarith)]
          ring
        have h2 := hS (axisPoint (2 * (2 * l))) (by rw [h1]; linarith)
        rwa [h1, mul_comm] at h2
      have h2l : pairCov β h (axisPoint (2 * l)) ≤ 1024 * K ^ 3 * ravg β (4 * (l : ℝ)) := by
        have h1 : siteLength (axisPoint (2 * l)) = 2 * (l : ℝ) := by
          rw [siteLength_axisPoint]
          push_cast
          exact max_eq_right (by linarith)
        have h2 := (pairCov_le hβ hplus h (axisPoint (2 * l))).trans
          (hA.pair_le_ravg hβ hR1 (axisPoint (2 * l)))
        rw [h1, min_eq_left (by linarith)] at h2
        have h3 := hA.ravg_growth hβ (r := 2 * (l : ℝ)) (R := 4 * (l : ℝ)) (by linarith)
          (by linarith)
        have h4 : 4 * (l : ℝ) / (2 * l) = 2 := by field_simp; norm_num
        rw [h4] at h3
        calc _ ≤ 8 * K ^ 2 * ravg β (2 * (l : ℝ)) := h2
          _ ≤ 8 * K ^ 2 * (32 * K * 2 ^ 2 * ravg β (4 * (l : ℝ))) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = 1024 * K ^ 3 * ravg β (4 * (l : ℝ)) := by ring
      have hratio : q ≤ pairCov β h (axisPoint (2 * (2 * l))) / pairCov β h (axisPoint (2 * l)) := by
        rw [le_div_iff₀ (hpos _)]
        calc q * pairCov β h (axisPoint (2 * l))
            ≤ q * (1024 * K ^ 3 * ravg β (4 * (l : ℝ))) := mul_le_mul_of_nonneg_left h2l hq0.le
          _ = ravg β (4 * (l : ℝ)) * c₁ := by rw [hq]; field_simp
          _ ≤ _ := h4l
      have hi' : 2 * (l : ℝ) ≤ i := by exact_mod_cast hi
      have he0 : 0 ≤ ((i : ℝ) - 2 * l) / l := div_nonneg (by linarith) hl0.le
      have he1 : ((i : ℝ) - 2 * l) / l ≤ i / l :=
        div_le_div_of_nonneg_right (by linarith) hl0.le
      have hexp : Real.exp (-(8 * κ / μ * i / R))
          ≤ (pairCov β h (axisPoint (2 * (2 * l))) / pairCov β h (axisPoint (2 * l)))
            ^ (((i : ℝ) - 2 * l) / l) := by
        calc Real.exp (-(8 * κ / μ * i / R)) ≤ Real.exp (Real.log q * (i / l)) := by
              refine Real.exp_le_exp.mpr ?_
              have h1 : (i : ℝ) / l ≤ 8 / (μ * R) * i := by
                rw [div_le_iff₀ hl0]
                have h2 : 1 ≤ 8 / (μ * R) * l := by
                  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
                  linarith
                nlinarith [Nat.cast_nonneg (α := ℝ) i]
              have h3 : κ * (i / l) ≤ κ * (8 / (μ * R) * i) := mul_le_mul_of_nonneg_left h1 hκ0
              have h4 : κ * (8 / (μ * R) * i) = 8 * κ / μ * i / R := by field_simp
              have h5 : Real.log q = -κ := by rw [hκ, neg_neg]
              rw [h5]
              linarith
          _ = q ^ ((i : ℝ) / l) := (Real.rpow_def_of_pos hq0 _).symm
          _ ≤ q ^ (((i : ℝ) - 2 * l) / l) := Real.rpow_le_rpow_of_exponent_ge hq0 hq1 he1
          _ ≤ _ := Real.rpow_le_rpow hq0.le hratio he0
      exact mul_le_mul (hnear (2 * (2 * l)) (by omega)) hexp (Real.exp_pos _).le (hpos _).le
  -- all terms
  intro j
  obtain ⟨i, hij⟩ := Nat.even_or_odd' j
  have hle : c₂ * pairCov β h (axisPoint (2 * i)) ≤ pairCov β h (axisPoint j) := by
    rcases hij with rfl | rfl
    · exact mul_le_of_le_one_left (hpos _).le hc₂1
    · exact pairCov_axis_succ hβ hplus hh1 (2 * i)
  refine le_trans ?_ hle
  have hij' : (i : ℝ) ≤ j := by
    have : i ≤ j := by omega
    exact_mod_cast this
  have hexp : Real.exp (-((8 * κ / μ + 1) * j / R)) ≤ Real.exp (-(8 * κ / μ * i / R)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ?_ hR0.le))
    have h1 : 0 ≤ 8 * κ / μ := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  calc c₂ * (c₁ / (16 * K)) * ravg β R * Real.exp (-((8 * κ / μ + 1) * j / R))
      ≤ c₂ * (c₁ / (16 * K)) * ravg β R * Real.exp (-(8 * κ / μ * i / R)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = c₂ * (c₁ / (16 * K) * ravg β R * Real.exp (-(8 * κ / μ * i / R))) := by ring
    _ ≤ c₂ * pairCov β h (axisPoint (2 * i)) := mul_le_mul_of_nonneg_left (heven i) hc₂0.le

/-- **The lower half of (1.3).** -/
theorem exists_pair_lower (hβ : 0 ≤ β) (hA : AvgBounds β ε K)
    (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplusb : PlusBoundaryBound (stateCorr β) (plusMean β)) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ R₀ ∧ ∀ R t : ℝ, R₀ ≤ R → 0 ≤ t → t ≤ t₁ → ∀ x : Site,
      c * ravg β (min (siteLength x) R) * Real.exp (-(C * siteLength x / R))
        ≤ pairCov β (t / blockScale (stateCorr β) R) x := by
  have hplus := tendsto_plusMean hβ hmom hplusb
  have hK := hA.K_pos hβ
  obtain ⟨μ, hμ0, hμ1, hshort⟩ := exists_short_lower hβ hA hmom hplusb ht₁
  obtain ⟨c, C, R₀, hc, hC, hR₀, haxis⟩ := exists_axis_lower hβ hA hmom hplusb ht₁
  refine ⟨min (54 * K)⁻¹ (c * (μ ^ 2 / (32 * K))), 3 * C, R₀, by positivity, by positivity, hR₀,
    fun R t hR ht0 ht x => ?_⟩
  have hR1 : 1 ≤ R := hR₀.trans hR
  have hR0 : 0 < R := by linarith
  set n := siteLength x with hn
  have hn1 : 1 ≤ n := one_le_siteLength x
  have hmin1 : 1 ≤ min n R := le_min hn1 hR1
  have hBmin := ravg_pos hβ hmin1
  have hB := ravg_pos hβ hR1
  rcases le_or_gt n (μ * R) with hnear | hfar
  · -- short distances
    have hnR : n ≤ R := hnear.trans (mul_le_of_le_one_left hR0.le hμ1)
    refine le_trans ?_ (hshort R t hR1 ht0 ht x hnear)
    rw [min_eq_left hnR] at hBmin ⊢
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))).trans ?_
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hBmin.le
  · -- long distances, by comparison with a point of the axis
    refine le_trans ?_ (pairCov_axis_le hβ hplus _ x)
    refine le_trans ?_ (haxis R t hR ht0 ht _)
    have hsum : ((∑ i, (x i).natAbs : ℕ) : ℝ) ≤ 3 * n := by
      have h1 : ∀ i, ((x i).natAbs : ℝ) ≤ n := fun i => by
        have h2 := (norm_le_pi_norm x i).trans (norm_le_siteLength x)
        rwa [Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs] at h2
      push_cast
      rw [Fin.sum_univ_three]
      linarith [h1 0, h1 1, h1 2]
    have hexp : Real.exp (-(3 * C * n / R))
        ≤ Real.exp (-(C * ((∑ i, (x i).natAbs : ℕ) : ℝ) / R)) := by
      refine Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ?_ hR0.le))
      nlinarith
    have hgrow : μ ^ 2 / (32 * K) * ravg β (min n R) ≤ ravg β R := by
      have h1 := hA.ravg_growth hβ hmin1 (min_le_right n R)
      have h2 : R / min n R ≤ μ⁻¹ := by
        rw [div_le_iff₀ (by linarith), inv_mul_eq_div, le_div_iff₀ hμ0, mul_comm]
        exact le_min hfar.le (mul_le_of_le_one_left hR0.le hμ1)
      have h3 : (R / min n R) ^ 2 ≤ μ⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      calc μ ^ 2 / (32 * K) * ravg β (min n R)
          ≤ μ ^ 2 / (32 * K) * (32 * K * (R / min n R) ^ 2 * ravg β R) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ μ ^ 2 / (32 * K) * (32 * K * μ⁻¹ ^ 2 * ravg β R) := by gcongr
        _ = ravg β R := by field_simp
    refine mul_le_mul ?_ hexp (Real.exp_pos _).le (by positivity)
    calc min (54 * K)⁻¹ (c * (μ ^ 2 / (32 * K))) * ravg β (min n R)
        ≤ c * (μ ^ 2 / (32 * K)) * ravg β (min n R) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hBmin.le
      _ = c * (μ ^ 2 / (32 * K) * ravg β (min n R)) := by ring
      _ ≤ c * ravg β R := mul_le_mul_of_nonneg_left hgrow hc.le

end IsingMag

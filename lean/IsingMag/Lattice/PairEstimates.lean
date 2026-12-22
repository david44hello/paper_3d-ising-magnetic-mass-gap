-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Neighbour

/-!
# The pair covariance at short distances

* The averages `A_r` for real `r`: comparison with natural `r`, decay and growth.
* `siteLength x = max 1 ‖x‖`, and the comparison of the zero-field pair function `G(x)` with
  `A_r` at this distance.
* `pair_le_expect`: the pair correlation in a field `h ≥ 0` is at least `G(x)`.
* `exists_short_lower`: `K_h(x)` is at least a constant times `A_n`, `n = max 1 ‖x‖`, as long as
  `n ≤ μ R` with a small constant `μ`.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β ε K Δ : ℝ}

/-- The average `A_r` for real `r` at the coupling `β`. -/
noncomputable abbrev ravg (β r : ℝ) : ℝ := realAverage (stateCorr β) r

theorem ravg_natCast (β : ℝ) (n : ℕ) : ravg β n = avg β n := by
  simp only [ravg, realAverage, Nat.floor_natCast, avg, cubeAverage]

theorem ravg_le_avg (hβ : 0 ≤ β) {r : ℝ} (hr : 1 ≤ r) : ravg β r ≤ avg β ⌊r⌋₊ := by
  have h1 : (1 : ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff r).mpr hr
  have h2 : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le (by linarith)
  exact div_le_div_of_nonneg_left (zero_le_one.trans (one_le_chi hβ _)) (by positivity)
    (pow_le_pow_left₀ (by linarith) h2 3)

theorem floor_ge_half {r : ℝ} (hr : 1 ≤ r) : r ≤ 2 * ⌊r⌋₊ := by
  have h1 : (1 : ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff r).mpr hr
  linarith [Nat.lt_floor_add_one r]

theorem avg_le_ravg (hβ : 0 ≤ β) {r : ℝ} (hr : 1 ≤ r) : avg β ⌊r⌋₊ ≤ 8 * ravg β r := by
  have h1 : (1 : ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff r).mpr hr
  have h2 := floor_ge_half hr
  have hr0 : 0 < r := by linarith
  have hchi : 0 ≤ chi β ⌊r⌋₊ := zero_le_one.trans (one_le_chi hβ _)
  have h3 : r ^ 3 ≤ (2 * (⌊r⌋₊ : ℝ)) ^ 3 := pow_le_pow_left₀ hr0.le h2 3
  change chi β ⌊r⌋₊ / (⌊r⌋₊ : ℝ) ^ 3 ≤ 8 * (chi β ⌊r⌋₊ / r ^ 3)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc chi β ⌊r⌋₊ * r ^ 3 ≤ chi β ⌊r⌋₊ * (2 * (⌊r⌋₊ : ℝ)) ^ 3 := mul_le_mul_of_nonneg_left h3 hchi
    _ = 8 * chi β ⌊r⌋₊ * (⌊r⌋₊ : ℝ) ^ 3 := by ring

theorem ravg_pos (hβ : 0 ≤ β) {r : ℝ} (hr : 1 ≤ r) : 0 < ravg β r := by
  have := one_le_chi hβ ⌊r⌋₊
  exact div_pos (zero_lt_one.trans_le this) (by positivity)

namespace AvgBounds

variable (hA : AvgBounds β ε K) (hβ : 0 ≤ β)

include hA hβ

/-- The averages decrease at least like `1 / r`. -/
theorem ravg_decay {r R : ℝ} (hr : 1 ≤ r) (hR : r ≤ R) :
    ravg β R ≤ 16 * K * (r / R) * ravg β r := by
  have hK := hA.K_pos hβ
  have hR1 : 1 ≤ R := hr.trans hR
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have f1 : 1 ≤ ⌊r⌋₊ := (Nat.one_le_floor_iff r).mpr hr
  have f2 : ⌊r⌋₊ ≤ ⌊R⌋₊ := Nat.floor_mono hR
  have f1' : (1 : ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast f1
  have f2' : (⌊r⌋₊ : ℝ) ≤ ⌊R⌋₊ := by exact_mod_cast f2
  have f3 : (0 : ℝ) < ⌊R⌋₊ := by linarith
  have hq1 : (⌊r⌋₊ : ℝ) / ⌊R⌋₊ ≤ 1 := (div_le_one f3).mpr f2'
  have hq2 : (⌊r⌋₊ : ℝ) / ⌊R⌋₊ ≤ 2 * (r / R) := by
    rw [div_le_iff₀ f3]
    have h1 := floor_ge_half hR1
    have h2 := Nat.floor_le hr0.le
    calc (⌊r⌋₊ : ℝ) ≤ r := h2
      _ = r / R * R := by field_simp
      _ ≤ r / R * (2 * ⌊R⌋₊) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * (r / R) * ⌊R⌋₊ := by ring
  have hpow : ((⌊r⌋₊ : ℝ) / ⌊R⌋₊) ^ (1 + ε) ≤ (⌊r⌋₊ : ℝ) / ⌊R⌋₊ := by
    have h := Real.rpow_le_rpow_of_exponent_ge (x := (⌊r⌋₊ : ℝ) / ⌊R⌋₊) (by positivity) hq1
      (show (1 : ℝ) ≤ 1 + ε by linarith [hA.eps_pos])
    rwa [Real.rpow_one] at h
  have hB := ravg_pos hβ hr
  calc ravg β R ≤ avg β ⌊R⌋₊ := ravg_le_avg hβ hR1
    _ ≤ K * ((⌊r⌋₊ : ℝ) / ⌊R⌋₊) ^ (1 + ε) * avg β ⌊r⌋₊ := hA.decay _ _ f1 f2
    _ ≤ K * (2 * (r / R)) * (8 * ravg β r) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hpow.trans hq2) hK.le) (avg_le_ravg hβ hr)
          (avg_pos hβ f1).le (by positivity)
    _ = 16 * K * (r / R) * ravg β r := by ring

theorem ravg_le {r R : ℝ} (hr : 1 ≤ r) (hR : r ≤ R) : ravg β R ≤ 16 * K * ravg β r := by
  have hK := hA.K_pos hβ
  have hR0 : 0 < R := by linarith
  refine (hA.ravg_decay hβ hr hR).trans
    (mul_le_mul_of_nonneg_right ?_ (ravg_pos hβ hr).le)
  exact mul_le_of_le_one_right (by positivity) ((div_le_one hR0).mpr hR)

/-- The averages decrease at most like `1 / r²`. -/
theorem ravg_growth {r R : ℝ} (hr : 1 ≤ r) (hR : r ≤ R) :
    ravg β r ≤ 32 * K * (R / r) ^ 2 * ravg β R := by
  have hK := hA.K_pos hβ
  have hR1 : 1 ≤ R := hr.trans hR
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have f1 : 1 ≤ ⌊r⌋₊ := (Nat.one_le_floor_iff r).mpr hr
  have f2 : ⌊r⌋₊ ≤ ⌊R⌋₊ := Nat.floor_mono hR
  have f1' : (1 : ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast f1
  have f2' : (⌊r⌋₊ : ℝ) ≤ ⌊R⌋₊ := by exact_mod_cast f2
  have f0 : (0 : ℝ) < ⌊r⌋₊ := by linarith
  have hq1 : 1 ≤ (⌊R⌋₊ : ℝ) / ⌊r⌋₊ := (one_le_div f0).mpr f2'
  have hq2 : (⌊R⌋₊ : ℝ) / ⌊r⌋₊ ≤ 2 * (R / r) := by
    rw [div_le_iff₀ f0]
    have h1 := floor_ge_half hr
    have h2 := Nat.floor_le hR0.le
    calc (⌊R⌋₊ : ℝ) ≤ R := h2
      _ = R / r * r := by field_simp
      _ ≤ R / r * (2 * ⌊r⌋₊) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * (R / r) * ⌊r⌋₊ := by ring
  have hpow : ((⌊R⌋₊ : ℝ) / ⌊r⌋₊) ^ (3 / 2 : ℝ) ≤ (2 * (R / r)) ^ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le hq1 (show (3 / 2 : ℝ) ≤ (2 : ℕ) by norm_num)
    rw [Real.rpow_natCast] at h
    exact h.trans (pow_le_pow_left₀ (by positivity) hq2 2)
  calc ravg β r ≤ avg β ⌊r⌋₊ := ravg_le_avg hβ hr
    _ ≤ K * ((⌊R⌋₊ : ℝ) / ⌊r⌋₊) ^ (3 / 2 : ℝ) * avg β ⌊R⌋₊ := hA.growth _ _ f1 f2
    _ ≤ K * (2 * (R / r)) ^ 2 * (8 * ravg β R) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hK.le) (avg_le_ravg hβ hR1)
          (avg_pos hβ (f1.trans f2)).le (by positivity)
    _ = 32 * K * (R / r) ^ 2 * ravg β R := by ring

end AvgBounds

/-! ### The pair function -/

/-- The length `max 1 ‖x‖` of a site. -/
noncomputable def siteLength (x : Site) : ℝ := max 1 ‖x‖

theorem one_le_siteLength (x : Site) : 1 ≤ siteLength x := le_max_left _ _

theorem norm_le_siteLength (x : Site) : ‖x‖ ≤ siteLength x := le_max_right _ _

/-- The norm of a site is a natural number. -/
theorem exists_norm_eq (x : Site) : ∃ n : ℕ, ‖x‖ = n := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun i => ‖x i‖) univ_nonempty
  refine ⟨(x i).natAbs, ?_⟩
  have h1 : ‖x‖ = ‖x i‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (mem_univ j)) (norm_le_pi_norm x i)
  rw [h1, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]

theorem siteLength_zero : siteLength 0 = 1 := by simp [siteLength]

/-- A site different from the origin has a positive integer norm, which is its length. -/
theorem exists_siteLength_eq {x : Site} (hx : x ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ ‖x‖ = n ∧ siteLength x = n := by
  obtain ⟨n, hn⟩ := exists_norm_eq x
  have h0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [hn] at h0
  have h1 : 1 ≤ n := by exact_mod_cast h0
  exact ⟨n, h1, hn, by rw [siteLength, hn]; exact max_eq_right (by exact_mod_cast h1)⟩

namespace AvgBounds

variable (hA : AvgBounds β ε K) (hβ : 0 ≤ β)

include hA hβ

/-- The pair function is at most a constant times the average at the distance `min n R`. -/
theorem pair_le_ravg {R : ℝ} (hR : 1 ≤ R) (x : Site) :
    stateCorr β 2 ![0, x] ≤ 8 * K ^ 2 * ravg β (min (siteLength x) R) := by
  have hK := hA.one_le
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  by_cases hx : x = 0
  · subst hx
    rw [siteLength_zero, min_eq_left hR, pair_self hβ]
    have h1 : (1 : ℝ) ≤ ravg β 1 := by
      have h := one_le_chi hβ 1
      have h2 : ravg β 1 = chi β 1 := by
        have h3 := ravg_natCast β 1
        rw [Nat.cast_one] at h3
        rw [h3, chi_eq β le_rfl]
        norm_num
      rw [h2]
      exact h
    nlinarith
  · obtain ⟨n, hn1, hn, hs⟩ := exists_siteLength_eq hx
    rw [hs]
    rcases le_total (n : ℝ) R with hnR | hnR
    · rw [min_eq_left hnR, ravg_natCast]
      have hp := avg_pos hβ hn1
      refine (hA.pair_le x n hn1 hn).trans (mul_le_mul_of_nonneg_right ?_ hp.le)
      nlinarith
    · rw [min_eq_right hnR]
      have hf : 1 ≤ ⌊R⌋₊ := (Nat.one_le_floor_iff R).mpr hR
      have h1 := hA.pair_far_le hβ hf (x := x)
        (by rw [hn]; exact (Nat.floor_le (by linarith)).trans hnR)
      refine h1.trans ?_
      calc K ^ 2 * avg β ⌊R⌋₊ ≤ K ^ 2 * (8 * ravg β R) :=
            mul_le_mul_of_nonneg_left (avg_le_ravg hβ hR) (by positivity)
        _ = 8 * K ^ 2 * ravg β R := by ring

/-- The average at the length of `x` is at most a constant times the pair function. -/
theorem ravg_le_pair (x : Site) : ravg β (siteLength x) ≤ 27 * K * stateCorr β 2 ![0, x] := by
  have hK := hA.one_le
  by_cases hx : x = 0
  · subst hx
    rw [siteLength_zero, pair_self hβ, mul_one]
    have h3 := ravg_natCast β 1
    rw [Nat.cast_one] at h3
    have h4 : chi β 1 ≤ 27 := by
      have h5 : chi β 1 ≤ ∑ _x ∈ cube 1, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => (abs_le.mp (abs_stateCorr_le_one hβ _)).2
      rw [Finset.sum_const, card_cube, nsmul_eq_mul] at h5
      norm_num at h5
      exact h5
    have h6 := chi_eq β (le_refl 1)
    norm_num at h6
    rw [h3, ← h6]
    linarith
  · obtain ⟨n, hn1, hn, hs⟩ := exists_siteLength_eq hx
    rw [hs, ravg_natCast]
    refine (hA.le_pair x n hn1 hn).trans
      (mul_le_mul_of_nonneg_right (by linarith) (stateCorr_nonneg hβ _))

end AvgBounds

/-! ### Correlation inequalities in infinite volume -/

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- A nonnegative field does not decrease the pair correlation. -/
theorem pair_le_expect {h : ℝ} (hh : 0 ≤ h) (x : Site) : stateCorr β 2 ![0, x]
    ≤ stateExpect β (constField h) fun σ => spin (σ 0) * spin (σ x) := by
  have hcont : Continuous fun σ : Site → Bool => spin (σ 0) * spin (σ x) :=
    (continuous_spin_apply 0).mul (continuous_spin_apply x)
  refine le_of_tendsto_of_tendsto (tendsto_boxCorr hβ ![0, x])
    (tendsto_boxExpect_cube hβ hplus (constField h) hcont) ?_
  obtain ⟨N, hN⟩ := exists_cube ![0, x]
  filter_upwards [eventually_ge_atTop N] with n hn
  have hz := hN n hn
  rw [boxCorr_of_mem β (cube n) ![0, x] hz]
  refine (gibbsMean_spinProd_mono _ _ (fun u v => coupling_nonneg hβ _ _) (fun u v => le_rfl) _
    (fun _ => h) (fun _ => le_rfl) (fun _ => hh) _).trans (le_of_eq ?_)
  refine congrArg _ (funext fun σ => ?_)
  rw [← prod_spin_eq_spinProd fun i => (⟨![0, x] i, hz i⟩ : cube n), Fin.prod_univ_two]
  have h0 : (0 : Site) ∈ cube n := hz 0
  have h1 : x ∈ cube n := hz 1
  simp only [extend, h0, h1, dite_true]
  rfl

theorem magnetization_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ magnetization β h := by
  refine ge_of_tendsto' (tendsto_boxMean_const hβ hplus h 0) fun n => ?_
  rw [boxMean_of_mem β _ (zero_mem_cube n)]
  have key := gibbsMean_spinProd_nonneg (fun u v : cube n => coupling β u v)
    (fun u v => coupling_nonneg hβ _ _) (fun _ => h) (fun _ => hh)
    (Pi.single ⟨0, zero_mem_cube n⟩ 1)
  have he : spinProd (Pi.single (⟨0, zero_mem_cube n⟩ : cube n) 1)
      = fun σ => spin (σ ⟨0, zero_mem_cube n⟩) := funext fun σ => spinProd_single _ σ
  rw [he] at key
  exact key

/-- The pair covariance is at least the zero-field pair function minus the square of the
magnetization. -/
theorem pair_sub_le_pairCov {h : ℝ} (hh : 0 ≤ h) (x : Site) :
    stateCorr β 2 ![0, x] - magnetization β h ^ 2 ≤ pairCov β h x := by
  rw [pairCov_eq hβ hplus]
  exact sub_le_sub_right (pair_le_expect hβ hplus hh x) _

end State

/-- The square of the magnetization at the magnetic scale is at most a constant times `A_R`. -/
theorem exists_magnetization_sq_le (hβ : 0 ≤ β) (hA : AvgBounds β ε K)
    (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplusb : PlusBoundaryBound (stateCorr β) (plusMean β)) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ D : ℝ, 0 < D ∧ ∀ R t : ℝ, 1 ≤ R → 0 ≤ t → t ≤ t₁ →
      magnetization β (t / blockScale (stateCorr β) R) ^ 2 ≤ D * ravg β R := by
  have hplus := tendsto_plusMean hβ hmom hplusb
  obtain ⟨C, hC, hmag⟩ := exists_magnetization_le hβ hmom hplusb ht₁
  obtain ⟨C', hC', hscale⟩ := hA.exists_blockScale_sq_le hβ
  refine ⟨8 * (C ^ 2 * C'), by positivity, fun R t hR ht0 ht => ?_⟩
  have hs := blockScale_pos hβ hR
  have hR0 : 0 < R := by linarith
  have h1 := pow_le_pow_left₀ (magnetization_nonneg hβ hplus (div_nonneg ht0 hs.le))
    (hmag R t hR ht0 ht) 2
  calc magnetization β (t / blockScale (stateCorr β) R) ^ 2
      ≤ (C * (blockScale (stateCorr β) R / R ^ 3)) ^ 2 := h1
    _ = C ^ 2 * (blockScale (stateCorr β) R ^ 2 / R ^ 6) := by field_simp
    _ ≤ C ^ 2 * (C' * (R ^ 6 * avg β ⌊R⌋₊) / R ^ 6) := by
        have := hscale R hR
        gcongr
    _ = C ^ 2 * C' * avg β ⌊R⌋₊ := by field_simp
    _ ≤ C ^ 2 * C' * (8 * ravg β R) :=
        mul_le_mul_of_nonneg_left (avg_le_ravg hβ hR) (by positivity)
    _ = 8 * (C ^ 2 * C') * ravg β R := by ring

/-- **The lower bound at short distances.** -/
theorem exists_short_lower (hβ : 0 ≤ β) (hA : AvgBounds β ε K)
    (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplusb : PlusBoundaryBound (stateCorr β) (plusMean β)) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ ∀ R t : ℝ, 1 ≤ R → 0 ≤ t → t ≤ t₁ → ∀ x : Site,
      siteLength x ≤ μ * R →
        (54 * K)⁻¹ * ravg β (siteLength x)
          ≤ pairCov β (t / blockScale (stateCorr β) R) x := by
  have hplus := tendsto_plusMean hβ hmom hplusb
  have hK := hA.K_pos hβ
  obtain ⟨D, hD, hmag⟩ := exists_magnetization_sq_le hβ hA hmom hplusb ht₁
  refine ⟨min 1 (54 * K * (16 * K * D))⁻¹, by positivity, min_le_left _ _,
    fun R t hR ht0 ht x hx => ?_⟩
  have hR0 : 0 < R := by linarith
  have hs := blockScale_pos hβ hR
  set n := siteLength x with hn
  have hn1 : 1 ≤ n := one_le_siteLength x
  have hnR : n ≤ R := hx.trans (mul_le_of_le_one_left hR0.le (min_le_left _ _))
  have hB := ravg_pos hβ hn1
  have h1 : (27 * K)⁻¹ * ravg β n ≤ stateCorr β 2 ![0, x] := by
    rw [inv_mul_le_iff₀ (by positivity)]
    exact hA.ravg_le_pair hβ x
  have hq : n / R ≤ (54 * K * (16 * K * D))⁻¹ := by
    rw [div_le_iff₀ hR0]
    exact hx.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le)
  have h2 : D * ravg β R ≤ (54 * K)⁻¹ * ravg β n := by
    calc D * ravg β R ≤ D * (16 * K * (n / R) * ravg β n) :=
          mul_le_mul_of_nonneg_left (hA.ravg_decay hβ hn1 hnR) hD.le
      _ = 16 * K * D * (n / R) * ravg β n := by ring
      _ ≤ 16 * K * D * (54 * K * (16 * K * D))⁻¹ * ravg β n := by gcongr
      _ = (54 * K)⁻¹ * ravg β n := by field_simp
  have h3 := pair_sub_le_pairCov hβ hplus (div_nonneg ht0 hs.le) x
  have h4 := hmag R t hR ht0 ht
  have h5 : (27 * K)⁻¹ * ravg β n = 2 * ((54 * K)⁻¹ * ravg β n) := by
    field_simp
    norm_num
  linarith

end IsingMag

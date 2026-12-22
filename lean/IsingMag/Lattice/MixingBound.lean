-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Mixing
public import IsingMag.Lattice.Flip
public import IsingMag.Lattice.Steps

/-!
# The uniform mixing bound (1.2)

The bound of `exists_event_mixing` at the magnetic scale `N = ⌊R⌋`, for both signs of the field, in
the form of Theorem 1.2, and its consequence for two single spins.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β ε K Δ : ℝ}

/-- The distance of two sites is a natural number. -/
theorem exists_nat_dist (x y : Site) : ∃ n : ℕ, dist x y = n := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := Fin 3)) fun i =>
    (x i - y i).natAbs
  refine ⟨(x i - y i).natAbs, le_antisymm ?_ ?_⟩
  · refine (dist_pi_le_iff (Nat.cast_nonneg _)).mpr fun j => ?_
    rw [Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hi ▸ Finset.le_sup' (fun i => (x i - y i).natAbs) (mem_univ j)
  · refine le_trans (le_of_eq ?_) (dist_le_pi_dist x y i)
    rw [Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

theorem dist_le_floor {x y : Site} {a : ℝ} (h : dist x y ≤ a) : dist x y ≤ (⌊a⌋₊ : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_dist x y
  rw [hn] at h ⊢
  exact_mod_cast Nat.le_floor h

theorem one_le_floor {a : ℝ} (ha : 1 ≤ a) : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by simpa using ha)

/-- The average for real radii against the average at the integer part. -/
theorem realAverage_le (hβ : 0 ≤ β) {a : ℝ} (ha : 1 ≤ a) :
    0 < realAverage (stateCorr β) a ∧ realAverage (stateCorr β) a ≤ avg β ⌊a⌋₊ ∧
      avg β ⌊a⌋₊ ≤ 8 * realAverage (stateCorr β) a := by
  have hn : 1 ≤ ⌊a⌋₊ := one_le_floor ha
  have hn0 : (1 : ℝ) ≤ ⌊a⌋₊ := by exact_mod_cast hn
  have hle := Nat.floor_le (by linarith : 0 ≤ a)
  have hlt := Nat.lt_floor_add_one a
  have hS := one_le_chi hβ ⌊a⌋₊
  have h1 : realAverage (stateCorr β) a = chi β ⌊a⌋₊ / a ^ 3 := rfl
  have h2 : avg β ⌊a⌋₊ = chi β ⌊a⌋₊ / (⌊a⌋₊ : ℝ) ^ 3 := rfl
  rw [h1, h2]
  refine ⟨by positivity, div_le_div_of_nonneg_left (by linarith) (by positivity) (by gcongr), ?_⟩
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : a ^ 3 ≤ (2 * (⌊a⌋₊ : ℝ)) ^ 3 := by gcongr; linarith
  calc chi β ⌊a⌋₊ * a ^ 3 ≤ chi β ⌊a⌋₊ * (2 * (⌊a⌋₊ : ℝ)) ^ 3 := by gcongr
    _ = _ := by ring

/-- The field `t / s_R` has the size of the magnetic scale `⌊R⌋`. -/
theorem exists_weakField (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplusb : PlusBoundaryBound (stateCorr β) (plusMean β)) (hA : AvgBounds β ε K) {t₀ t₁ : ℝ}
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) : ∃ Θ : ℝ, 0 < Θ ∧ ∀ t R : ℝ, t₀ ≤ t → t ≤ t₁ → 1 ≤ R →
      WeakField β (t / blockScale (stateCorr β) R) ⌊R⌋₊ Θ := by
  obtain ⟨C, hC, hm⟩ := exists_magnetization_le hβ hmom hplusb (ht₀.trans_le ht)
  obtain ⟨c, hc, hlow⟩ := hA.exists_le_blockScale_sq hβ
  obtain ⟨C', hC', hup⟩ := hA.exists_blockScale_sq_le hβ
  have ht₁ : 0 < t₁ := ht₀.trans_le ht
  refine ⟨max (t₁ ^ 2 / c) (8 * (C * C') / t₀), by positivity, fun t R h0 h1 hR => ?_⟩
  have hs := blockScale_pos hβ hR
  set s := blockScale (stateCorr β) R with hsdef
  set N := ⌊R⌋₊ with hN
  have hN1 : 1 ≤ N := one_le_floor hR
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNR : (N : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hRN : R ≤ 2 * N := by have := Nat.lt_floor_add_one R; rw [← hN] at this; linarith
  have hAN := avg_pos hβ hN1
  have ht0 : 0 < t := ht₀.trans_le h0
  have hlow' := hlow R hR
  have hup' := hup R hR
  refine ⟨by positivity, ?_, ?_⟩
  · refine le_trans ?_ (le_max_left _ _)
    rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hc]
    have h2 : (N : ℝ) ^ 6 * avg β N ≤ R ^ 6 * avg β N := by gcongr
    calc t ^ 2 * ((N : ℝ) ^ 6 * avg β N) * c = t ^ 2 * (c * ((N : ℝ) ^ 6 * avg β N)) := by ring
      _ ≤ t₁ ^ 2 * s ^ 2 := by
          refine mul_le_mul (by gcongr) ?_ (by positivity) (by positivity)
          exact (mul_le_mul_of_nonneg_left h2 hc.le).trans hlow'
  · refine (hm R t hR ht0.le h1).trans ?_
    have h3 : 8 * (C * C') / t₀ * (t / s) * ((N : ℝ) ^ 3 * avg β N)
        ≤ max (t₁ ^ 2 / c) (8 * (C * C') / t₀) * (t / s) * ((N : ℝ) ^ 3 * avg β N) := by
      gcongr
      exact le_max_right _ _
    refine le_trans ?_ h3
    have h4 : s / R ^ 3 ≤ C' * (R ^ 3 * avg β N) / s := by
      rw [div_le_div_iff₀ (by positivity) hs]
      calc s * s = s ^ 2 := by ring
        _ ≤ C' * (R ^ 6 * avg β N) := hup'
        _ = _ := by ring
    have h5 : R ^ 3 ≤ 8 * (N : ℝ) ^ 3 := by
      calc R ^ 3 ≤ (2 * (N : ℝ)) ^ 3 := by gcongr
        _ = _ := by ring
    have h6 : 1 ≤ t / t₀ := by rw [le_div_iff₀ ht₀, one_mul]; exact h0
    calc C * (s / R ^ 3) ≤ C * (C' * (R ^ 3 * avg β N) / s) := by gcongr
      _ ≤ C * (C' * (8 * (N : ℝ) ^ 3 * avg β N) / s) := by gcongr
      _ = C * (C' * (8 * (N : ℝ) ^ 3 * avg β N) / s) * 1 := (mul_one _).symm
      _ ≤ C * (C' * (8 * (N : ℝ) ^ 3 * avg β N) / s) * (t / t₀) := by gcongr
      _ = _ := by field_simp

/-- The number of steps of the iteration that fit into the distance `r`. -/
theorem exists_steps (lam K₂ : ℕ) {C θ₀ : ℝ} (hC : 0 < C) (hθ₀ : 0 < θ₀) :
    ∃ c C' : ℝ, 0 < c ∧ 0 < C' ∧ ∀ (R r : ℝ) (L : ℕ), 1 ≤ R → 1 ≤ L → (L : ℝ) ≤ lam * R →
      C' * R ≤ r → ∃ k : ℕ, ((K₂ : ℝ) + 24 * (k + 1)) * L ≤ r ∧ C * (1 / 2) ^ k ≤ θ₀ ∧
        C * (1 / 2) ^ k ≤ C' * Real.exp (-(c * r / R)) := by
  set l : ℝ := lam + 1 with hl
  have hl0 : 0 < l := by positivity
  set D : ℝ := (K₂ : ℝ) + 48 with hD
  have hD0 : 0 < D := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `k` is at least `r / (24 L) - D / 24`
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, C * (1 / 2) ^ k₀ ≤ θ₀ := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul C
    rw [mul_zero] at h1
    exact (h1.eventually_le_const hθ₀).exists
  refine ⟨Real.log 2 / (24 * l), max (l * (D + 24 * k₀)) (C * Real.exp (Real.log 2 * D)),
    by positivity, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun R r L hR hL hLR hr => ?_⟩
  have hR0 : 0 < R := by linarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hLR' : (L : ℝ) ≤ l * R := hLR.trans (by rw [hl]; nlinarith)
  have hr1 : l * (D + 24 * k₀) * R ≤ r :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hR0.le).trans hr
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr1
  have hrL : D + 24 * k₀ ≤ r / L := by
    rw [le_div_iff₀ hL0]
    calc (D + 24 * k₀) * L ≤ (D + 24 * k₀) * (l * R) := by gcongr
      _ = l * (D + 24 * k₀) * R := by ring
      _ ≤ r := hr1
  set k := ⌊(r / L - K₂ - 24) / 24⌋₊ with hk
  have hnum : 0 ≤ (r / L - K₂ - 24) / 24 := by
    have : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
    rw [hD] at hrL
    linarith
  have h1 : (k : ℝ) ≤ (r / L - K₂ - 24) / 24 := Nat.floor_le hnum
  have h2 : (r / L - K₂ - 24) / 24 < k + 1 := Nat.lt_floor_add_one _
  have hkk : k₀ ≤ k := Nat.le_floor (by rw [hD] at hrL; linarith)
  refine ⟨k, ?_, ?_, ?_⟩
  · rw [← le_div_iff₀ hL0]
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) hk₀
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hkk
  · have h3 : ((1 : ℝ) / 2) ^ k = Real.exp (-(Real.log 2 * k)) := by
      rw [Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log two_pos, one_div, inv_pow]
    have h4 : Real.log 2 / (24 * l) * r / R ≤ Real.log 2 * (r / L) / 24 := by
      have : r / (l * R) ≤ r / L := div_le_div_of_nonneg_left hr0.le hL0 hLR'
      calc Real.log 2 / (24 * l) * r / R = Real.log 2 * (r / (l * R)) / 24 := by field_simp
        _ ≤ _ := by gcongr
    have h5 : -(Real.log 2 * k) ≤ Real.log 2 * D + -(Real.log 2 / (24 * l) * r / R) := by
      have h6 : r / L / 24 - D ≤ k := by rw [hD]; nlinarith [Nat.cast_nonneg (α := ℝ) K₂]
      have h7 := mul_le_mul_of_nonneg_left h6 hlog.le
      nlinarith
    rw [h3]
    calc C * Real.exp (-(Real.log 2 * k))
        ≤ C * Real.exp (Real.log 2 * D + -(Real.log 2 / (24 * l) * r / R)) := by gcongr
      _ = C * Real.exp (Real.log 2 * D) * Real.exp (-(Real.log 2 / (24 * l) * r / R)) := by
          rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end IsingMag

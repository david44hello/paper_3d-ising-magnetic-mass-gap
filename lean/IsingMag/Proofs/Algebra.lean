-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Defs.Exponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Algebraic and elementary-analytic rows

Proofs of the rows `sec1_exponents`, `eq_2_1_b_ratio`, `eq_2_2_consequences`,
`lemma_3_2_exponents`, `lemma_3_2_first_cost` and `sec6_3_choice_of_r` of
`IsingMag.Paper.Statements`. Each `X_proof` has exactly the type of the row `X`.
-/

@[expose] public section

open Filter Topology Set

namespace IsingMag

/-! ## Section 1: the exponents -/

theorem sec1_exponents_proof (Δ : ℝ) (h1 : 1 / 2 < Δ) (h2 : Δ < 3 / 4) :
    9 / 4 < yh Δ ∧ yh Δ < 5 / 2 ∧ 1 / 5 < pExp Δ ∧ pExp Δ < 1 / 3 ∧
      deltaExp Δ = (3 - Δ) / Δ ∧ 3 < deltaExp Δ ∧ deltaExp Δ < 5 ∧
      3 / 5 < alphaExp Δ ∧ alphaExp Δ < 2 / 3 := by
  have hy : 0 < 3 - Δ := by linarith
  have hΔ : 0 < Δ := by linarith
  have hp1 : 1 / 5 < Δ / (3 - Δ) := by rw [lt_div_iff₀ hy]; linarith
  have hp2 : Δ / (3 - Δ) < 1 / 3 := by rw [div_lt_iff₀ hy]; linarith
  have hd : 1 / (Δ / (3 - Δ)) = (3 - Δ) / Δ := one_div_div Δ (3 - Δ)
  have hd1 : 3 < (3 - Δ) / Δ := by rw [lt_div_iff₀ hΔ]; linarith
  have hd2 : (3 - Δ) / Δ < 5 := by rw [div_lt_iff₀ hΔ]; linarith
  simp only [alphaExp, deltaExp, pExp, yh]
  refine ⟨by linarith, by linarith, hp1, hp2, hd, ?_, ?_, by linarith, by linarith⟩
  · rw [hd]; exact hd1
  · rw [hd]; exact hd2

/-! ## Section 2: the magnetic scale -/

theorem eq_2_1_b_ratio_proof (Δ : ℝ) (s : ℝ → ℝ) (hs : ∀ R, 1 ≤ R → 0 < s R) (a : ℝ)
    (ha : 0 < a) (hrv : Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ yh Δ))) :
    Tendsto (fun R => bScale s (a * R) / bScale s R) atTop (𝓝 (a ^ Δ)) := by
  have hlim : a ^ Δ = a ^ (3 : ℕ) / a ^ yh Δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub ha, yh]
    congr 1
    push_cast
    ring
  rw [hlim]
  have hne : a ^ yh Δ ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have h2 : Tendsto (fun R => a ^ (3 : ℕ) / (s (a * R) / s R)) atTop
      (𝓝 (a ^ (3 : ℕ) / a ^ yh Δ)) :=
    tendsto_const_nhds.div hrv hne
  apply h2.congr'
  filter_upwards [eventually_ge_atTop (max 1 (1 / a))] with R hR
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
  have haR : 1 ≤ a * R := by
    have h1a : 1 / a ≤ R := le_trans (le_max_right _ _) hR
    rw [div_le_iff₀ ha] at h1a
    linarith
  have hs1 : s R ≠ 0 := (hs R hR1).ne'
  have hs2 : s (a * R) ≠ 0 := (hs (a * R) haR).ne'
  have hRne : R ≠ 0 := by positivity
  simp only [bScale]
  field_simp

theorem eq_2_2_consequences_proof (A χ s : ℝ → ℝ) (hA : ∀ r, 1 ≤ r → 0 < A r)
    (hχ : ∀ r, 1 ≤ r → χ r = r ^ 3 * A r) (c ε : ℝ) (hc : 0 < c)
    (hlow : ∀ r L, 1 ≤ r → r ≤ L → c * (L / r) ^ (1 + ε) ≤ A r / A L)
    (c₁ C₁ : ℝ) (hc₁ : 0 < c₁)
    (hs : ∀ r, 1 ≤ r → c₁ * (r ^ 3 * Real.sqrt (A r)) ≤ s r ∧ s r ≤ C₁ * (r ^ 3 * Real.sqrt (A r))) :
    (∃ C : ℝ, ∀ r L, 1 ≤ r → r ≤ L → χ L / χ r ≤ C * (L / r) ^ (2 - ε)) ∧
      ∀ r, 1 ≤ r → c₁ ^ 2 * A r ≤ (bScale s r)⁻¹ ^ 2 ∧ (bScale s r)⁻¹ ^ 2 ≤ C₁ ^ 2 * A r := by
  refine ⟨⟨c⁻¹, fun r L hr hrL => ?_⟩, fun r hr => ?_⟩
  · have hL : 1 ≤ L := le_trans hr hrL
    have hAr := hA r hr
    have hAL := hA L hL
    have hrpos : 0 < r := by linarith
    have hLpos : 0 < L := by linarith
    have hq : 0 < L / r := div_pos hLpos hrpos
    have hpos : 0 < c * (L / r) ^ (1 + ε) := mul_pos hc (Real.rpow_pos_of_pos hq _)
    have h1 : A L / A r ≤ (c * (L / r) ^ (1 + ε))⁻¹ :=
      calc A L / A r = (A r / A L)⁻¹ := (inv_div _ _).symm
        _ ≤ (c * (L / r) ^ (1 + ε))⁻¹ := inv_anti₀ hpos (hlow r L hr hrL)
    have h2 : (L / r) ^ (2 - ε) = (L / r) ^ (3 : ℕ) / (L / r) ^ (1 + ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hq]
      congr 1
      push_cast
      ring
    rw [hχ L hL, hχ r hr, h2]
    calc L ^ 3 * A L / (r ^ 3 * A r) = (L / r) ^ 3 * (A L / A r) := by
          field_simp
      _ ≤ (L / r) ^ 3 * (c * (L / r) ^ (1 + ε))⁻¹ :=
          mul_le_mul_of_nonneg_left h1 (pow_pos hq 3).le
      _ = c⁻¹ * ((L / r) ^ 3 / (L / r) ^ (1 + ε)) := by
          rw [mul_inv]
          ring
  · have hAr := hA r hr
    have hrpos : 0 < r := by linarith
    obtain ⟨hlo, hhi⟩ := hs r hr
    have hsq : 0 < Real.sqrt (A r) := Real.sqrt_pos.2 hAr
    have hr3 : 0 < r ^ 3 := pow_pos hrpos 3
    have hlow0 : 0 < c₁ * (r ^ 3 * Real.sqrt (A r)) := mul_pos hc₁ (mul_pos hr3 hsq)
    have hspos : 0 < s r := lt_of_lt_of_le hlow0 hlo
    have hb : (bScale s r)⁻¹ ^ 2 = s r ^ 2 / (r ^ 3) ^ 2 := by
      simp only [bScale]
      rw [inv_div, div_pow]
    have hsqA : Real.sqrt (A r) ^ 2 = A r := Real.sq_sqrt hAr.le
    have hr6 : 0 < (r ^ 3) ^ 2 := pow_pos hr3 2
    rw [hb]
    constructor
    · rw [le_div_iff₀ hr6]
      calc c₁ ^ 2 * A r * (r ^ 3) ^ 2 = (c₁ * (r ^ 3 * Real.sqrt (A r))) ^ 2 := by
            rw [mul_pow, mul_pow, hsqA]
            ring
        _ ≤ s r ^ 2 := pow_le_pow_left₀ hlow0.le hlo 2
    · rw [div_le_iff₀ hr6]
      calc s r ^ 2 ≤ (C₁ * (r ^ 3 * Real.sqrt (A r))) ^ 2 := pow_le_pow_left₀ hspos.le hhi 2
        _ = C₁ ^ 2 * A r * (r ^ 3) ^ 2 := by
            rw [mul_pow, mul_pow, hsqA]
            ring

/-! ## Section 3: the exponent bookkeeping of Lemma 3.2 -/

theorem lemma_3_2_exponents_proof (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ J : ℕ, 4 < J ∧ γ * (1 - ε) < ε / 2 ∧ 2 * (1 + γ) < γ * J ∧
      Tendsto (fun K : ℝ => K ^ (-ε / 2 + γ * (1 - ε)) + K ^ (2 * (1 + γ) - γ * J)) atTop
        (𝓝 0) := by
  have h1ε : 0 < 1 - ε := by linarith
  set γ : ℝ := ε / (4 * (1 - ε)) with hγdef
  have hγ : 0 < γ := div_pos hε0 (by linarith)
  have hγε : γ * (1 - ε) = ε / 4 := by
    rw [hγdef]
    field_simp
  obtain ⟨J, hJ4, hJ⟩ : ∃ J : ℕ, 4 < J ∧ 2 * (1 + γ) < γ * J := by
    refine ⟨⌈2 * (1 + γ) / γ⌉₊ + 5, by omega, ?_⟩
    have hceil := Nat.le_ceil (2 * (1 + γ) / γ)
    rw [div_le_iff₀ hγ] at hceil
    push_cast
    nlinarith
  refine ⟨γ, hγ, J, hJ4, by rw [hγε]; linarith, hJ, ?_⟩
  have e1 : -ε / 2 + γ * (1 - ε) = -(ε / 4) := by rw [hγε]; ring
  have e2 : 2 * (1 + γ) - γ * J = -(γ * J - 2 * (1 + γ)) := by ring
  rw [e1, e2]
  have hsum := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < ε / 4)).add
    (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < γ * J - 2 * (1 + γ)))
  rwa [add_zero] at hsum

theorem lemma_3_2_first_cost_proof (χ : ℝ → ℝ) (hχ : ∀ u, 1 ≤ u → 0 < χ u) (C ε γ : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ : 0 < γ)
    (hgrowth : ∀ u v, 1 ≤ v → v ≤ u → χ u / χ v ≤ C * (u / v) ^ (2 - ε)) :
    ∃ C' : ℝ, ∀ R K : ℝ, 1 ≤ R → 1 ≤ K → 2 ≤ R * K ^ (-γ) →
      (⌊R * K ^ (-γ)⌋₊ : ℝ) / (⌈K * R⌉₊ : ℝ) * (χ R / χ ⌊R * K ^ (-γ)⌋₊) *
          Real.sqrt (χ ⌈K * R⌉₊ / χ R) ≤
        C' * K ^ (-ε / 2 + γ * (1 - ε)) := by
  have hχ1 := hχ 1 le_rfl
  have hC1 : 1 ≤ C := by
    have h := hgrowth 1 1 le_rfl le_rfl
    rwa [div_self hχ1.ne', div_one, Real.one_rpow, mul_one] at h
  have hC0 : 0 ≤ C := by linarith
  have h2e : 0 ≤ 2 - ε := by linarith
  refine ⟨C * Real.sqrt C * ((2 : ℝ) ^ (2 - ε) * Real.sqrt ((2 : ℝ) ^ (2 - ε))), ?_⟩
  intro R K hR hK hx
  have hKpos : 0 < K := by linarith
  have hRpos : 0 < R := by linarith
  have hG : 0 < K ^ γ := Real.rpow_pos_of_pos hKpos γ
  have hG1 : 1 ≤ K ^ γ := Real.one_le_rpow hK hγ.le
  have hxR : R * K ^ (-γ) = R / K ^ γ := by rw [Real.rpow_neg hKpos.le, div_eq_mul_inv]
  have hx2 : 2 ≤ R / K ^ γ := by rw [← hxR]; exact hx
  have hd_le : (⌊R * K ^ (-γ)⌋₊ : ℝ) ≤ R / K ^ γ := by
    rw [← hxR]
    exact Nat.floor_le (mul_nonneg hRpos.le (Real.rpow_nonneg hKpos.le _))
  have hd_gt : R / K ^ γ - 1 < (⌊R * K ^ (-γ)⌋₊ : ℝ) := by
    rw [← hxR]
    exact Nat.sub_one_lt_floor _
  have hKR1 : 1 ≤ K * R := by nlinarith
  have hL_ge : K * R ≤ (⌈K * R⌉₊ : ℝ) := Nat.le_ceil _
  have hL_lt : (⌈K * R⌉₊ : ℝ) < K * R + 1 := Nat.ceil_lt_add_one (by linarith)
  set d : ℕ := ⌊R * K ^ (-γ)⌋₊ with hd
  set L : ℕ := ⌈K * R⌉₊ with hL
  -- elementary facts on `d` and `L`
  have hdx : R / K ^ γ / 2 ≤ (d : ℝ) := by linarith
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hdpos : (0 : ℝ) < d := by linarith
  have hdR : (d : ℝ) ≤ R := le_trans hd_le (div_le_self hRpos.le hG1)
  have hRL : R ≤ (L : ℝ) := by nlinarith
  have hLpos : (0 : ℝ) < L := by linarith
  -- the three factors
  have hT1 : (d : ℝ) / L ≤ 1 / (K ^ γ * K) := by
    rw [div_le_div_iff₀ hLpos (mul_pos hG hKpos), one_mul]
    have h1 : (d : ℝ) * K ^ γ ≤ R := by rwa [le_div_iff₀ hG] at hd_le
    nlinarith [mul_le_mul_of_nonneg_right h1 hKpos.le]
  have hRd : R / d ≤ 2 * K ^ γ := by
    rw [div_le_iff₀ hdpos]
    have hcancel : R / K ^ γ * K ^ γ = R := div_mul_cancel₀ R hG.ne'
    nlinarith [mul_le_mul_of_nonneg_right hdx hG.le]
  have hT2 : χ R / χ d ≤ C * (2 * K ^ γ) ^ (2 - ε) :=
    calc χ R / χ d ≤ C * (R / d) ^ (2 - ε) := hgrowth R d hd1 hdR
      _ ≤ C * (2 * K ^ γ) ^ (2 - ε) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (div_nonneg hRpos.le hdpos.le) hRd h2e) hC0
  have hLR : (L : ℝ) / R ≤ 2 * K := by
    rw [div_le_iff₀ hRpos]
    linarith
  have hT3 : Real.sqrt (χ L / χ R) ≤ Real.sqrt (C * (2 * K) ^ (2 - ε)) := by
    apply Real.sqrt_le_sqrt
    calc χ L / χ R ≤ C * (L / R) ^ (2 - ε) := hgrowth L R hR hRL
      _ ≤ C * (2 * K) ^ (2 - ε) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (div_nonneg hLpos.le hRpos.le) hLR h2e) hC0
  -- nonnegativity
  have hT2n : 0 ≤ χ R / χ d := div_nonneg (hχ R hR).le (hχ d hd1).le
  have hB1n : 0 ≤ 1 / (K ^ γ * K) := (one_div_pos.2 (mul_pos hG hKpos)).le
  have hB2n : 0 ≤ C * (2 * K ^ γ) ^ (2 - ε) :=
    mul_nonneg hC0 (Real.rpow_nonneg (by linarith) _)
  -- the rpow bookkeeping
  have hsqrtK : Real.sqrt (K ^ (2 - ε)) = K ^ ((2 - ε) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hKpos.le]
    congr 1
    ring
  have hKe : K ^ ((2 - ε) / 2) = K ^ (-ε / 2) * K := by
    rw [← Real.rpow_add_one hKpos.ne']
    congr 1
    ring
  have hGe : (K ^ γ) ^ (2 - ε) = (K ^ γ) ^ (1 - ε) * K ^ γ := by
    rw [← Real.rpow_add_one hG.ne']
    congr 1
    ring
  have hKexp : K ^ (-ε / 2 + γ * (1 - ε)) = (K ^ γ) ^ (1 - ε) * K ^ (-ε / 2) := by
    rw [Real.rpow_add hKpos, Real.rpow_mul hKpos.le]
    ring
  have hGne : K ^ γ ≠ 0 := hG.ne'
  have hKne : K ≠ 0 := hKpos.ne'
  calc (d : ℝ) / L * (χ R / χ d) * Real.sqrt (χ L / χ R)
      ≤ 1 / (K ^ γ * K) * (C * (2 * K ^ γ) ^ (2 - ε)) *
          Real.sqrt (C * (2 * K) ^ (2 - ε)) :=
        mul_le_mul (mul_le_mul hT1 hT2 hT2n hB1n) hT3 (Real.sqrt_nonneg _)
          (mul_nonneg hB1n hB2n)
    _ = C * Real.sqrt C * ((2 : ℝ) ^ (2 - ε) * Real.sqrt ((2 : ℝ) ^ (2 - ε))) *
          K ^ (-ε / 2 + γ * (1 - ε)) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hG.le,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hKpos.le, Real.sqrt_mul hC0,
          Real.sqrt_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _), hsqrtK, hGe, hKe,
          hKexp]
        field_simp

/-! ## Section 6: the choice of `r` -/

theorem sec6_3_choice_of_r_proof (C ν ρ m : ℝ) (h : ν * (1 + 2 * ρ) < m) :
    ∀ᶠ r : ℝ in atTop, C * r ^ 6 * Real.exp (-m * r) ≤ Real.exp (-(ν * (1 + 2 * ρ)) * r) := by
  set k := m - ν * (1 + 2 * ρ) with hk
  have hkpos : 0 < k := by rw [hk]; linarith
  have ht : Tendsto (fun r : ℝ => C * (r ^ (6 : ℝ) * Real.exp (-k * r))) atTop (𝓝 (C * 0)) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 6 k hkpos).const_mul C
  rw [mul_zero] at ht
  have hev := (tendsto_order.1 ht).2 1 one_pos
  filter_upwards [hev] with r hr
  rw [Real.rpow_ofNat] at hr
  have hsplit : Real.exp (-m * r) = Real.exp (-k * r) * Real.exp (-(ν * (1 + 2 * ρ)) * r) := by
    rw [← Real.exp_add]
    congr 1
    rw [hk]
    ring
  rw [hsplit]
  calc C * r ^ 6 * (Real.exp (-k * r) * Real.exp (-(ν * (1 + 2 * ρ)) * r))
      = C * (r ^ 6 * Real.exp (-k * r)) * Real.exp (-(ν * (1 + 2 * ρ)) * r) := by ring
    _ ≤ 1 * Real.exp (-(ν * (1 + 2 * ρ)) * r) :=
        mul_le_mul_of_nonneg_right hr.le (Real.exp_pos _).le
    _ = Real.exp (-(ν * (1 + 2 * ρ)) * r) := one_mul _

end IsingMag

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Definitions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Finite algebra and elementary analysis

Cross ratios of positive tables (Section 3.3), contractivity from reflection positivity (Section 5.4),
the scaling of the gap, and the edge factor and the Asano contraction for the zeros (Section 7.2).
-/

@[expose] public section

namespace IsingMag

/-! ## Section 3.3: the cross ratios -/

/-- The log of a cross ratio of positive reals. -/
lemma finite_log_cross {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Real.log (a * b / (c * d)) = Real.log a + Real.log b - Real.log c - Real.log d := by
  rw [Real.log_div (mul_pos ha hb).ne' (mul_pos hc hd).ne', Real.log_mul ha.ne' hb.ne',
    Real.log_mul hc.ne' hd.ne']
  ring

/-- Two-sided multiplicative bounds give a bound on the absolute log of the ratio. -/
lemma finite_abs_log_div_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : a ≤ Real.exp c * b)
    (h2 : b ≤ Real.exp c * a) : |Real.log (a / b)| ≤ c := by
  have l1 := Real.log_le_log ha h1
  have l2 := Real.log_le_log hb h2
  rw [Real.log_mul (Real.exp_pos c).ne' hb.ne', Real.log_exp] at l1
  rw [Real.log_mul (Real.exp_pos c).ne' ha.ne', Real.log_exp] at l2
  rw [Real.log_div ha.ne' hb.ne', abs_le]
  constructor <;> linarith

/-- The FKG lattice condition in log form. -/
lemma finite_fkg_log {α β : Type*} [Lattice α] [Lattice β] (p : α × β → ℝ) (hp : ∀ x, 0 < p x)
    (hfkg : ∀ x y, p x * p y ≤ p (x ⊔ y) * p (x ⊓ y)) (x y : α × β) :
    Real.log (p x) + Real.log (p y) ≤ Real.log (p (x ⊔ y)) + Real.log (p (x ⊓ y)) := by
  rw [← Real.log_mul (hp x).ne' (hp y).ne', ← Real.log_mul (hp _).ne' (hp _).ne']
  exact Real.log_le_log (mul_pos (hp x) (hp y)) (hfkg x y)

/-- The three FKG instances used for the cross ratios. With `F(i,j) = log p(i,⊤) - log p(i,j)`
they say `F(i,j) ≤ F(⊤,j)`, `F(⊥,j) ≤ F(i,j)` and `F(⊤,j) - F(⊥,j) ≤ B_*`. -/
lemma finite_band {α β : Type*} [Lattice α] [BoundedOrder α] [Lattice β] [BoundedOrder β]
    (p : α × β → ℝ) (hp : ∀ x, 0 < p x)
    (hfkg : ∀ x y, p x * p y ≤ p (x ⊔ y) * p (x ⊓ y)) (i : α) (j : β) :
    Real.log (p (i, ⊤)) + Real.log (p (⊤, j)) ≤ Real.log (p (⊤, ⊤)) + Real.log (p (i, j)) ∧
    Real.log (p (⊥, ⊤)) + Real.log (p (i, j)) ≤ Real.log (p (i, ⊤)) + Real.log (p (⊥, j)) ∧
    Real.log (p (⊤, ⊥)) + Real.log (p (⊥, j)) ≤ Real.log (p (⊤, j)) + Real.log (p (⊥, ⊥)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using finite_fkg_log p hp hfkg (i, ⊤) (⊤, j)
  · simpa using finite_fkg_log p hp hfkg (⊥, ⊤) (i, j)
  · simpa using finite_fkg_log p hp hfkg (⊤, ⊥) (⊥, j)

theorem sec3_3_cross_ratio_proof {α β : Type*} [Fintype α] [Fintype β] [Lattice α] [BoundedOrder α]
    [Lattice β] [BoundedOrder β] (p : α × β → ℝ) (hp : ∀ x, 0 < p x)
    (hfkg : ∀ x y, p x * p y ≤ p (x ⊔ y) * p (x ⊓ y)) :
    let B := Real.log (p (⊤, ⊤) * p (⊥, ⊥) / (p (⊤, ⊥) * p (⊥, ⊤)))
    (∀ i i' : α, ∀ j j' : β,
        |Real.log (p (i, j) * p (i', j') / (p (i, j') * p (i', j)))| ≤ 2 * B) ∧
      ∀ (i : α) (j : β),
        |Real.log (p (i, j) * (∑ x, p x) / ((∑ j', p (i, j')) * (∑ i', p (i', j))))| ≤ 2 * B := by
  intro B
  have hB : B = Real.log (p (⊤, ⊤)) + Real.log (p (⊥, ⊥)) - Real.log (p (⊤, ⊥)) -
      Real.log (p (⊥, ⊤)) :=
    finite_log_cross (hp (⊤, ⊤)) (hp (⊥, ⊥)) (hp (⊤, ⊥)) (hp (⊥, ⊤))
  have key : ∀ (i i' : α) (j j' : β), Real.log (p (i, j)) + Real.log (p (i', j')) ≤
      2 * B + Real.log (p (i, j')) + Real.log (p (i', j)) := by
    intro i i' j j'
    obtain ⟨a1, -, -⟩ := finite_band p hp hfkg i j'
    obtain ⟨-, b1, c1⟩ := finite_band p hp hfkg i' j'
    obtain ⟨a2, -, -⟩ := finite_band p hp hfkg i' j
    obtain ⟨-, b2, c2⟩ := finite_band p hp hfkg i j
    linarith
  have mult : ∀ (i i' : α) (j j' : β),
      p (i, j) * p (i', j') ≤ Real.exp (2 * B) * (p (i, j') * p (i', j)) := by
    intro i i' j j'
    calc p (i, j) * p (i', j')
        = Real.exp (Real.log (p (i, j)) + Real.log (p (i', j'))) := by
          rw [Real.exp_add, Real.exp_log (hp _), Real.exp_log (hp _)]
      _ ≤ Real.exp (2 * B + Real.log (p (i, j')) + Real.log (p (i', j))) :=
          Real.exp_le_exp.mpr (key i i' j j')
      _ = Real.exp (2 * B) * (p (i, j') * p (i', j)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (hp _), Real.exp_log (hp _), mul_assoc]
  refine ⟨fun i i' j j' => ?_, fun i j => ?_⟩
  · rw [finite_log_cross (hp _) (hp _) (hp _) (hp _), abs_le]
    have k1 := key i i' j j'
    have k2 := key i i' j' j
    constructor <;> linarith
  · have hZ : 0 < ∑ x, p x := Finset.sum_pos (fun x _ => hp x) ⟨(⊥, ⊥), Finset.mem_univ _⟩
    have hV : 0 < ∑ j', p (i, j') := Finset.sum_pos (fun _ _ => hp _) ⟨⊥, Finset.mem_univ _⟩
    have hU : 0 < ∑ i', p (i', j) := Finset.sum_pos (fun _ _ => hp _) ⟨⊥, Finset.mem_univ _⟩
    have hprod : (∑ j', p (i, j')) * (∑ i', p (i', j)) =
        ∑ x : α × β, p (i, x.2) * p (x.1, j) := by
      simp only [Fintype.sum_prod_type, Fintype.sum_mul_sum]
      exact Finset.sum_comm
    have h1 : p (i, j) * (∑ x, p x) ≤
        Real.exp (2 * B) * ((∑ j', p (i, j')) * (∑ i', p (i', j))) := by
      rw [hprod, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => mult i x.1 j x.2
    have h2 : (∑ j', p (i, j')) * (∑ i', p (i', j)) ≤
        Real.exp (2 * B) * (p (i, j) * (∑ x, p x)) := by
      rw [hprod, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => mult i x.1 x.2 j
    exact finite_abs_log_div_le (mul_pos (hp _) hZ) (mul_pos hV hU) h1 h2

/-! ## Section 5.4: covariance domination and contractivity -/

theorem sec5_4_cov_domination_proof {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (Inc : Set E) (hassoc : ∀ f ∈ Inc, ∀ g ∈ Inc, 0 ≤ B f g)
    (D Dp F Fp : E) (hD₁ : Dp + D ∈ Inc) (hD₂ : Dp - D ∈ Inc) (hF₁ : Fp + F ∈ Inc)
    (hF₂ : Fp - F ∈ Inc) :
    |B D F| ≤ B Dp Fp := by
  have h1 := hassoc _ hD₁ _ hF₁
  have h2 := hassoc _ hD₂ _ hF₂
  have h3 := hassoc _ hD₁ _ hF₂
  have h4 := hassoc _ hD₂ _ hF₁
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h1 h2 h3 h4
  rw [abs_le]
  constructor <;> linarith

/-- The doubling iteration: `(N u / N 0)^(2^n) ≤ N (2^n u) / N 0`. -/
lemma finite_contract_iter (N : ℝ → ℝ) (hN : ∀ u, 0 ≤ u → 0 ≤ N u)
    (hcs : ∀ u, 0 ≤ u → N u ^ 2 ≤ N 0 * N (2 * u)) (h0 : 0 < N 0) (u : ℝ) (hu : 0 ≤ u) :
    ∀ n : ℕ, (N u / N 0) ^ (2 ^ n) ≤ N (2 ^ n * u) / N 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 ≤ (N u / N 0) ^ (2 ^ n) := pow_nonneg (div_nonneg (hN u hu) h0.le) _
    have hv : 0 ≤ (2 : ℝ) ^ n * u := mul_nonneg (pow_nonneg (by norm_num) n) hu
    have e : (2 : ℝ) * (2 ^ n * u) = 2 ^ (n + 1) * u := by ring
    calc (N u / N 0) ^ (2 ^ (n + 1)) = ((N u / N 0) ^ (2 ^ n)) ^ 2 := by
          rw [pow_succ, pow_mul]
      _ ≤ (N (2 ^ n * u) / N 0) ^ 2 := pow_le_pow_left₀ hpos ih 2
      _ = N (2 ^ n * u) ^ 2 / N 0 ^ 2 := by rw [div_pow]
      _ ≤ (N 0 * N (2 * (2 ^ n * u))) / N 0 ^ 2 := by
          gcongr
          exact hcs _ hv
      _ = N (2 ^ (n + 1) * u) / N 0 := by
          rw [e, sq, mul_div_mul_left _ _ h0.ne']

theorem sec5_4_contractivity_proof (N : ℝ → ℝ) (hN : ∀ u, 0 ≤ u → 0 ≤ N u)
    (hcs : ∀ u, 0 ≤ u → N u ^ 2 ≤ N 0 * N (2 * u)) (hbdd : ∃ C, ∀ u, 0 ≤ u → N u ≤ C) :
    ∀ u, 0 ≤ u → N u ≤ N 0 := by
  intro u hu
  obtain ⟨C, hC⟩ := hbdd
  rcases (hN 0 le_rfl).eq_or_lt with h0 | h0
  · have hsq := hcs u hu
    rw [← h0, zero_mul] at hsq
    have hz : N u = 0 := by
      have := hN u hu
      nlinarith
    rw [hz, ← h0]
  · by_contra hlt
    rw [not_le] at hlt
    have hr1 : 1 < N u / N 0 := by rw [one_lt_div h0]; exact hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / N 0) hr1
    have h2n : (N u / N 0) ^ n ≤ (N u / N 0) ^ (2 ^ n) :=
      pow_le_pow_right₀ hr1.le n.lt_two_pow_self.le
    have hb : N (2 ^ n * u) / N 0 ≤ C / N 0 := by
      gcongr
      exact hC _ (mul_nonneg (pow_nonneg (by norm_num) n) hu)
    have := finite_contract_iter N hN hcs h0 u hu n
    linarith

/-! ## Theorem 1.1: the gap law -/

theorem thm_1_1_gap_law_proof (y : ℝ) (hy : 0 < y) (gap : ℝ → ℝ)
    (hscale : ∀ b, 0 < b → ∀ t, gap (b ^ y * t) = b * gap t) (hsymm : ∀ t, gap (-t) = gap t) :
    ∀ t, t ≠ 0 → gap t = |t| ^ (1 / y) * gap 1 := by
  have hpos : ∀ t, 0 < t → gap t = t ^ (1 / y) * gap 1 := by
    intro t ht
    have hb : 0 < t ^ (1 / y) := Real.rpow_pos_of_pos ht _
    have := hscale _ hb 1
    rw [← Real.rpow_mul ht.le, one_div_mul_cancel hy.ne', Real.rpow_one, mul_one] at this
    exact this
  intro t ht
  rcases ht.lt_or_gt with hneg | hpos'
  · rw [abs_of_neg hneg, ← hpos (-t) (neg_pos.mpr hneg), hsymm]
  · rw [abs_of_pos hpos', hpos t hpos']

/-! ## Section 7.2: the Lee–Yang edge factor and the Asano contraction -/

theorem sec7_2_edge_factor_proof (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    (∀ u : ℂ, ‖1 + lam * u‖ ^ 2 - ‖lam + u‖ ^ 2 = (1 - lam ^ 2) * (1 - ‖u‖ ^ 2)) ∧
      ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → 1 + lam * (u + v) + u * v ≠ 0 := by
  have hid : ∀ u : ℂ, ‖1 + lam * u‖ ^ 2 - ‖lam + u‖ ^ 2 = (1 - lam ^ 2) * (1 - ‖u‖ ^ 2) := by
    intro u
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im]
    ring
  refine ⟨hid, ?_⟩
  intro u v hu hv hzero
  have hsplit : 1 + (lam : ℂ) * u = -(v * ((lam : ℂ) + u)) := by linear_combination hzero
  have hnorm : ‖1 + (lam : ℂ) * u‖ = ‖v‖ * ‖(lam : ℂ) + u‖ := by
    rw [hsplit, norm_neg, norm_mul]
  have hident := hid u
  rw [hnorm, mul_pow] at hident
  have hlam : 0 < 1 - lam ^ 2 := by nlinarith
  have hu2 : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hRHS : 0 < (1 - lam ^ 2) * (1 - ‖u‖ ^ 2) := mul_pos hlam hu2
  have hLHS : ‖v‖ ^ 2 * ‖(lam : ℂ) + u‖ ^ 2 - ‖(lam : ℂ) + u‖ ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg ‖(lam : ℂ) + u‖]
  linarith

/-- A root of `D r² + b r + A` built from a square root `s` of the discriminant. -/
lemma finite_asano_root (A b D s r : ℂ) (hs : b ^ 2 - 4 * D * A = s * s)
    (hr : 2 * D * r = -b + s) : 4 * D * (A + b * r + D * r * r) = 0 := by
  linear_combination (2 * b + 2 * D * r + (-b + s)) * hr - hs

/-- On the diagonal `u = v` the quadratic `A + (B + C) u + D u²` has no root in the open disk;
its two roots have product `A / D`, so `‖D‖ ≤ ‖A‖`. -/
lemma finite_asano_norm_le (A B C D : ℂ)
    (h : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → A + B * u + C * v + D * u * v ≠ 0) (hD : D ≠ 0) :
    ‖D‖ ≤ ‖A‖ := by
  have h2D : (2 : ℂ) * D ≠ 0 := mul_ne_zero two_ne_zero hD
  have h4D : (4 : ℂ) * D ≠ 0 := mul_ne_zero (by norm_num) hD
  obtain ⟨s, hs⟩ : ∃ s : ℂ, (B + C) ^ 2 - 4 * D * A = s * s :=
    ⟨((B + C) ^ 2 - 4 * D * A) ^ (((2 : ℕ) : ℂ)⁻¹), by
      rw [← sq, Complex.cpow_nat_inv_pow _ two_ne_zero]⟩
  have hs' : (B + C) ^ 2 - 4 * D * A = (-s) * (-s) := by rw [hs]; ring
  obtain ⟨r₁, e₁⟩ : ∃ r : ℂ, 2 * D * r = -(B + C) + s :=
    ⟨(-(B + C) + s) / (2 * D), mul_div_cancel₀ _ h2D⟩
  obtain ⟨r₂, e₂⟩ : ∃ r : ℂ, 2 * D * r = -(B + C) + -s :=
    ⟨(-(B + C) + -s) / (2 * D), mul_div_cancel₀ _ h2D⟩
  have hroot : ∀ r : ℂ, 4 * D * (A + (B + C) * r + D * r * r) = 0 → 1 ≤ ‖r‖ := by
    intro r hq
    by_contra hlt
    rw [not_le] at hlt
    have hq' : A + (B + C) * r + D * r * r = 0 := (mul_eq_zero.mp hq).resolve_left h4D
    apply h r r hlt hlt
    linear_combination hq'
  have n₁ := hroot r₁ (finite_asano_root A (B + C) D s r₁ hs e₁)
  have n₂ := hroot r₂ (finite_asano_root A (B + C) D (-s) r₂ hs' e₂)
  have hprod : D * (r₁ * r₂) = A := by
    have hm : (2 * D * r₁) * (2 * D * r₂) = 4 * D * A := by
      rw [e₁, e₂]
      linear_combination hs
    apply mul_left_cancel₀ h4D
    linear_combination hm
  have hnorm := congrArg norm hprod
  rw [norm_mul, norm_mul] at hnorm
  have h12 : 1 ≤ ‖r₁‖ * ‖r₂‖ := one_le_mul_of_one_le_of_one_le n₁ n₂
  calc ‖D‖ = ‖D‖ * 1 := (mul_one _).symm
    _ ≤ ‖D‖ * (‖r₁‖ * ‖r₂‖) := mul_le_mul_of_nonneg_left h12 (norm_nonneg D)
    _ = ‖A‖ := hnorm

theorem sec7_2_asano_contraction_proof (A B C D : ℂ)
    (h : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → A + B * u + C * v + D * u * v ≠ 0) :
    A ≠ 0 ∧ ‖D‖ ≤ ‖A‖ ∧ ∀ w : ℂ, ‖w‖ < 1 → A + D * w ≠ 0 := by
  have hA : A ≠ 0 := by
    have := h 0 0 (by simp) (by simp)
    simpa using this
  have hDA : ‖D‖ ≤ ‖A‖ := by
    by_cases hD : D = 0
    · rw [hD, norm_zero]
      exact norm_nonneg A
    · exact finite_asano_norm_le A B C D h hD
  refine ⟨hA, hDA, ?_⟩
  intro w hw hzero
  have hAw : A = -(D * w) := by linear_combination hzero
  have hnorm : ‖A‖ = ‖D‖ * ‖w‖ := by rw [hAw, norm_neg, norm_mul]
  have hApos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have k1 : ‖D‖ * ‖w‖ ≤ ‖A‖ * ‖w‖ := mul_le_mul_of_nonneg_right hDA (norm_nonneg w)
  have k2 : ‖A‖ * ‖w‖ < ‖A‖ * 1 := mul_lt_mul_of_pos_left hw hApos
  linarith

end IsingMag

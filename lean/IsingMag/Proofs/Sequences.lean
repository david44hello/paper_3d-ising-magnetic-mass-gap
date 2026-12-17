-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Sequences: log-convexity, the lattice mass, decay, the recursion, nonconstancy

Proofs of the rows `sec4_logconvex_lower`, `eq_4_1_lattice_mass`, `sec6_1_logconvex_decay`,
`sec6_2_recursion` and `cor_8_2_nonconstant`.

The common tool is discrete convexity: if the increments `f (i + 1) - f i` of a real sequence are
nondecreasing, then an increment over `n` steps is squeezed between `n` times the first and `n`
times the last one-step increment.
-/

@[expose] public section

open Filter Topology Set

namespace IsingMag

/-! ### Discrete convexity -/

/-- With nondecreasing increments, `f (a + n) - f a ≤ n (f (a + n + 1) - f (a + n))`. -/
theorem seqs_incr_le (f : ℕ → ℝ) (hd : Monotone fun i => f (i + 1) - f i) (a n : ℕ) :
    f (a + n) - f a ≤ n * (f (a + n + 1) - f (a + n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : f (a + n + 1) - f (a + n) ≤ f (a + n + 1 + 1) - f (a + n + 1) :=
      hd (Nat.le_succ (a + n))
    have h2 : (n : ℝ) * (f (a + n + 1) - f (a + n)) ≤
        n * (f (a + n + 1 + 1) - f (a + n + 1)) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
    rw [show a + (n + 1) = a + n + 1 by omega]
    push_cast
    linarith

/-- With nondecreasing increments, `n (f (a + 1) - f a) ≤ f (a + n) - f a`. -/
theorem seqs_incr_ge (f : ℕ → ℝ) (hd : Monotone fun i => f (i + 1) - f i) (a n : ℕ) :
    n * (f (a + 1) - f a) ≤ f (a + n) - f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : f (a + 1) - f a ≤ f (a + n + 1) - f (a + n) := hd (Nat.le_add_right a n)
    rw [show a + (n + 1) = a + n + 1 by omega]
    push_cast
    linarith

/-- A positive log-convex sequence has nondecreasing log-increments. -/
theorem seqs_log_incr_mono (k : ℕ → ℝ) (hk : ∀ j, 0 < k j)
    (hlc : ∀ j, 1 ≤ j → k j ^ 2 ≤ k (j - 1) * k (j + 1)) :
    Monotone fun i => Real.log (k (i + 1)) - Real.log (k i) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have h := hlc (n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h
  have h2 : Real.log (k (n + 1) ^ 2) ≤ Real.log (k n * k (n + 1 + 1)) :=
    Real.log_le_log (pow_pos (hk _) 2) h
  rw [Real.log_pow, Real.log_mul (hk n).ne' (hk _).ne'] at h2
  push_cast at h2
  show Real.log (k (n + 1)) - Real.log (k n) ≤ Real.log (k (n + 1 + 1)) - Real.log (k (n + 1))
  linarith

/-! ### Section 4 -/

theorem sec4_logconvex_lower_proof (k : ℕ → ℝ) (hk : ∀ j, 0 < k j)
    (hlc : ∀ j, 1 ≤ j → k j ^ 2 ≤ k (j - 1) * k (j + 1)) (l j : ℕ) (hl : 1 ≤ l) (hj : 2 * l ≤ j) :
    k (2 * l) * (k (2 * l) / k l) ^ (((j : ℝ) - 2 * l) / l) ≤ k j := by
  have hd := seqs_log_incr_mono k hk hlc
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨n, rfl⟩ : ∃ n, j = 2 * l + n := ⟨j - 2 * l, by omega⟩
  have hkey : (Real.log (k (2 * l)) - Real.log (k l)) * (n / l) ≤
      Real.log (k (2 * l + n)) - Real.log (k (2 * l)) := by
    have hA : Real.log (k (2 * l)) - Real.log (k l) ≤
        l * (Real.log (k (2 * l + 1)) - Real.log (k (2 * l))) := by
      have h := seqs_incr_le (fun i => Real.log (k i)) hd l l
      rw [show l + l = 2 * l by ring] at h
      exact h
    have h1 : (Real.log (k (2 * l)) - Real.log (k l)) / l ≤
        Real.log (k (2 * l + 1)) - Real.log (k (2 * l)) := by
      rw [div_le_iff₀ hlpos]; linarith
    have hB : (n : ℝ) * (Real.log (k (2 * l + 1)) - Real.log (k (2 * l))) ≤
        Real.log (k (2 * l + n)) - Real.log (k (2 * l)) :=
      seqs_incr_ge (fun i => Real.log (k i)) hd (2 * l) n
    calc (Real.log (k (2 * l)) - Real.log (k l)) * (n / l)
        = n * ((Real.log (k (2 * l)) - Real.log (k l)) / l) := by ring
      _ ≤ n * (Real.log (k (2 * l + 1)) - Real.log (k (2 * l))) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
      _ ≤ _ := hB
  have hcast : (((2 * l + n : ℕ) : ℝ) - 2 * l) / l = n / l := by push_cast; ring
  rw [hcast, Real.rpow_def_of_pos (div_pos (hk _) (hk _)), Real.log_div (hk _).ne' (hk _).ne']
  calc k (2 * l) * Real.exp ((Real.log (k (2 * l)) - Real.log (k l)) * (n / l))
      = Real.exp (Real.log (k (2 * l)) +
          (Real.log (k (2 * l)) - Real.log (k l)) * (n / l)) := by
        rw [Real.exp_add, Real.exp_log (hk _)]
    _ ≤ Real.exp (Real.log (k (2 * l + n))) := Real.exp_le_exp.mpr (by linarith)
    _ = k (2 * l + n) := Real.exp_log (hk _)

/-! ### Equation (4.1) -/

/-- The slope from `0`, `(log k (n+1) - log k 0)/(n+1)`, is nondecreasing. -/
theorem seqs_slope_mono (k : ℕ → ℝ) (hk : ∀ j, 0 < k j)
    (hlc : ∀ j, 1 ≤ j → k j ^ 2 ≤ k (j - 1) * k (j + 1)) :
    Monotone fun n : ℕ => (Real.log (k (n + 1)) - Real.log (k 0)) / ((n + 1 : ℕ) : ℝ) := by
  have hd := seqs_log_incr_mono k hk hlc
  refine monotone_nat_of_le_succ fun n => ?_
  have hA : Real.log (k (0 + (n + 1))) - Real.log (k 0) ≤
      ((n + 1 : ℕ) : ℝ) * (Real.log (k (0 + (n + 1) + 1)) - Real.log (k (0 + (n + 1)))) :=
    seqs_incr_le (fun i => Real.log (k i)) hd 0 (n + 1)
  simp only [zero_add] at hA
  show (Real.log (k (n + 1)) - Real.log (k 0)) / ((n + 1 : ℕ) : ℝ) ≤
    (Real.log (k (n + 1 + 1)) - Real.log (k 0)) / ((n + 1 + 1 : ℕ) : ℝ)
  have hp1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hp2 : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hp1 hp2]
  push_cast at hA ⊢
  nlinarith

theorem eq_4_1_lattice_mass_proof (k : ℕ → ℝ) (hk : ∀ j, 0 < k j)
    (hlc : ∀ j, 1 ≤ j → k j ^ 2 ≤ k (j - 1) * k (j + 1)) (R c C a₁ a₂ : ℝ) (_hR : 0 < R)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hbounds : ∀ j : ℕ, a₁ * Real.exp (-C * j / R) ≤ k j ∧ k j ≤ a₂ * Real.exp (-c * j / R)) :
    ∃ μ : ℝ, Tendsto (fun j : ℕ => -Real.log (k j) / j) atTop (𝓝 μ) ∧ c / R ≤ μ ∧ μ ≤ C / R := by
  -- log bounds at the index `n + 1`
  have hlogup : ∀ n : ℕ, Real.log (k (n + 1)) ≤ Real.log a₂ - c * ((n + 1 : ℕ) : ℝ) / R := by
    intro n
    have h := Real.log_le_log (hk _) (hbounds (n + 1)).2
    rw [Real.log_mul ha₂.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    linarith [show -c * ((n + 1 : ℕ) : ℝ) / R = -(c * ((n + 1 : ℕ) : ℝ) / R) by ring]
  have hloglo : ∀ n : ℕ, Real.log a₁ - C * ((n + 1 : ℕ) : ℝ) / R ≤ Real.log (k (n + 1)) := by
    intro n
    have h := Real.log_le_log (by positivity) (hbounds (n + 1)).1
    rw [Real.log_mul ha₁.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    linarith [show -C * ((n + 1 : ℕ) : ℝ) / R = -(C * ((n + 1 : ℕ) : ℝ) / R) by ring]
  -- the monotone slope sequence and its limit
  set g : ℕ → ℝ := fun n => (Real.log (k (n + 1)) - Real.log (k 0)) / ((n + 1 : ℕ) : ℝ) with hg
  have hgmono : Monotone g := seqs_slope_mono k hk hlc
  have hgbdd : BddAbove (range g) := by
    refine ⟨|Real.log a₂ - Real.log (k 0)| + |c / R|, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hx1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    show (Real.log (k (n + 1)) - Real.log (k 0)) / ((n + 1 : ℕ) : ℝ) ≤ _
    rw [div_le_iff₀ hx]
    have h1 := hlogup n
    have h2 : Real.log a₂ - Real.log (k 0) ≤
        |Real.log a₂ - Real.log (k 0)| * ((n + 1 : ℕ) : ℝ) := by
      nlinarith [abs_nonneg (Real.log a₂ - Real.log (k 0)),
        le_abs_self (Real.log a₂ - Real.log (k 0))]
    have h3 : -(c / R) * ((n + 1 : ℕ) : ℝ) ≤ |c / R| * ((n + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (neg_le_abs _) hx.le
    have h4 : c * ((n + 1 : ℕ) : ℝ) / R = (c / R) * ((n + 1 : ℕ) : ℝ) := by ring
    nlinarith
  have hgt : Tendsto g atTop (𝓝 (⨆ i, g i)) := tendsto_atTop_ciSup hgmono hgbdd
  set L := ⨆ i, g i with hL
  have h0 : Tendsto (fun n : ℕ => Real.log (k 0) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat (Real.log (k 0)))
  have hshift : Tendsto (fun n : ℕ => -Real.log (k (n + 1)) / ((n + 1 : ℕ) : ℝ)) atTop
      (𝓝 (-L)) := by
    have hfun : (fun n : ℕ => -Real.log (k (n + 1)) / ((n + 1 : ℕ) : ℝ)) =
        fun n => -g n - Real.log (k 0) / ((n + 1 : ℕ) : ℝ) := by
      funext n
      simp only [hg]
      ring
    rw [hfun]
    simpa using hgt.neg.sub h0
  refine ⟨-L, (tendsto_add_atTop_iff_nat 1).mp hshift, ?_, ?_⟩
  · -- lower bound
    have hlow : Tendsto (fun n : ℕ => -Real.log a₂ / ((n + 1 : ℕ) : ℝ) + c / R) atTop
        (𝓝 (c / R)) := by
      have := ((tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_const_div_atTop_nhds_zero_nat (-Real.log a₂))).add_const (c / R)
      simpa using this
    refine le_of_tendsto_of_tendsto' hlow hshift fun n => ?_
    have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h1 := hlogup n
    rw [div_add' _ _ _ hx.ne', div_le_div_iff_of_pos_right hx]
    have h4 : c / R * ((n + 1 : ℕ) : ℝ) = c * ((n + 1 : ℕ) : ℝ) / R := by ring
    linarith
  · -- upper bound
    have hup : Tendsto (fun n : ℕ => -Real.log a₁ / ((n + 1 : ℕ) : ℝ) + C / R) atTop
        (𝓝 (C / R)) := by
      have := ((tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_const_div_atTop_nhds_zero_nat (-Real.log a₁))).add_const (C / R)
      simpa using this
    refine le_of_tendsto_of_tendsto' hshift hup fun n => ?_
    have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h1 := hloglo n
    rw [div_add' _ _ _ hx.ne', div_le_div_iff_of_pos_right hx]
    have h4 : C / R * ((n + 1 : ℕ) : ℝ) = C * ((n + 1 : ℕ) : ℝ) / R := by ring
    linarith

/-! ### Section 6.1 -/

/-- A vanishing term forces the next one to vanish. -/
theorem seqs_zero_succ (a : ℕ → ℝ)
    (hlc : ∀ n, 1 ≤ n → a n ^ 2 ≤ a (n - 1) * a (n + 1)) (n : ℕ) (h0 : a n = 0) :
    a (n + 1) = 0 := by
  have h := hlc (n + 1) (by omega)
  simp only [Nat.add_sub_cancel, h0, zero_mul] at h
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h (sq_nonneg _))

/-- Ratio monotonicity in cross-multiplied form (valid also with vanishing terms):
`a (n + 1) a (n + j) ≤ a (n + j + 1) a n`. -/
theorem seqs_cross (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hlc : ∀ n, 1 ≤ n → a n ^ 2 ≤ a (n - 1) * a (n + 1)) (n j : ℕ) :
    a (n + 1) * a (n + j) ≤ a (n + j + 1) * a n := by
  induction j with
  | zero => simp [mul_comm]
  | succ j ih =>
    have h := hlc (n + j + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    rw [show n + (j + 1) = n + j + 1 by omega]
    rcases (ha (n + j + 1)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact mul_nonneg (ha _) (ha _)
    · have h1 : a (n + 1) * a (n + j + 1) ^ 2 ≤ a (n + 1) * (a (n + j) * a (n + j + 1 + 1)) :=
        mul_le_mul_of_nonneg_left h (ha _)
      have h2 : a (n + 1) * a (n + j) * a (n + j + 1 + 1) ≤
          a (n + j + 1) * a n * a (n + j + 1 + 1) :=
        mul_le_mul_of_nonneg_right ih (ha _)
      have h3 : a (n + j + 1) * (a (n + 1) * a (n + j + 1)) ≤
          a (n + j + 1) * (a (n + j + 1 + 1) * a n) := by
        nlinarith
      exact le_of_mul_le_mul_left h3 hpos

/-- One step of the decay: `a (n + 1) ≤ e^{-μ} a n`. -/
theorem seqs_decay_step (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hlc : ∀ n, 1 ≤ n → a n ^ 2 ≤ a (n - 1) * a (n + 1)) (μ : ℝ)
    (hlim : ∀ ν, ν < μ → ∀ᶠ n : ℕ in atTop, a n ≤ Real.exp (-ν * n)) (n : ℕ) :
    a (n + 1) ≤ Real.exp (-μ) * a n := by
  by_contra hcon
  push Not at hcon
  have hn : 0 < a n := by
    rcases (ha n).eq_or_lt with h0 | h0
    · have h1 := seqs_zero_succ a hlc n h0.symm
      rw [h1, ← h0, mul_zero] at hcon
      exact absurd hcon (lt_irrefl 0)
    · exact h0
  have hn1 : 0 < a (n + 1) := lt_of_le_of_lt (mul_nonneg (Real.exp_pos _).le (ha n)) hcon
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = a (n + 1) / a n := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρ]; exact div_pos hn1 hn
  have hρgt : Real.exp (-μ) < ρ := by rw [hρ, lt_div_iff₀ hn]; exact hcon
  have hgrow : ∀ j : ℕ, a n * ρ ^ j ≤ a (n + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hc := seqs_cross a ha hlc n j
      have h1 : ρ * a (n + j) ≤ a (n + j + 1) := by
        rw [hρ, div_mul_eq_mul_div, div_le_iff₀ hn]; exact hc
      rw [pow_succ, show n + (j + 1) = n + j + 1 by omega]
      calc a n * (ρ ^ j * ρ) = ρ * (a n * ρ ^ j) := by ring
        _ ≤ ρ * a (n + j) := mul_le_mul_of_nonneg_left ih hρpos.le
        _ ≤ a (n + j + 1) := h1
  have hlogρ : -μ < Real.log ρ := by
    rw [← Real.log_exp (-μ)]; exact Real.log_lt_log (Real.exp_pos _) hρgt
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (μ - Real.log ρ) / 2 := ⟨_, rfl⟩
  have hνμ : ν < μ := by rw [hν]; linarith
  have hq : 1 < ρ * Real.exp ν := by
    rw [← Real.exp_log hρpos, ← Real.exp_add, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by rw [hν]; linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim ν hνμ)
  have hpos2 : 0 < a n * Real.exp (ν * n) := mul_pos hn (Real.exp_pos _)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop (1 / (a n * Real.exp (ν * n))))
  obtain ⟨j, hj⟩ : ∃ j, j = N + J := ⟨_, rfl⟩
  have hjJ := hJ j (by omega)
  have hb := hN (n + j) (by omega)
  have hg := hgrow j
  rw [div_lt_iff₀ hpos2] at hjJ
  have hrw : (ρ * Real.exp ν) ^ j * (a n * Real.exp (ν * n)) =
      a n * ρ ^ j * Real.exp (ν * ((n + j : ℕ) : ℝ)) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    rw [show ν * ((n : ℝ) + j) = ν * n + j * ν by ring, Real.exp_add]
    ring
  have hfin : a n * ρ ^ j * Real.exp (ν * ((n + j : ℕ) : ℝ)) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right (hg.trans hb)
      (Real.exp_pos (ν * ((n + j : ℕ) : ℝ))).le
    rw [← Real.exp_add, show -ν * ((n + j : ℕ) : ℝ) + ν * ((n + j : ℕ) : ℝ) = 0 by ring,
      Real.exp_zero] at h1
    exact h1
  linarith

theorem sec6_1_logconvex_decay_proof (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hlc : ∀ n, 1 ≤ n → a n ^ 2 ≤ a (n - 1) * a (n + 1)) (μ : ℝ)
    (hlim : ∀ ν, ν < μ → ∀ᶠ n : ℕ in atTop, a n ≤ Real.exp (-ν * n)) :
    ∀ n : ℕ, a n ≤ a 0 * Real.exp (-n * μ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc a (n + 1) ≤ Real.exp (-μ) * a n := seqs_decay_step a ha hlc μ hlim n
      _ ≤ Real.exp (-μ) * (a 0 * Real.exp (-n * μ)) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = a 0 * Real.exp (-((n + 1 : ℕ) : ℝ) * μ) := by
          rw [show -((n + 1 : ℕ) : ℝ) * μ = -μ + -n * μ by push_cast; ring, Real.exp_add]
          ring

/-! ### Section 6.2 -/

theorem sec6_2_recursion_proof (P : ℝ → ℝ) (β m C : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hm : 0 < m) (hθ : Real.exp (m * β) < 2) (hbdd : ∃ B, ∀ r, 1 / 2 ≤ r → |P r| ≤ B)
    (hrec : ∀ r, 1 ≤ r → P r ≤ P (r - β) / 2 + C * Real.exp (-m * r)) :
    ∃ C' : ℝ, ∀ r, 1 / 2 ≤ r → P r ≤ C' * Real.exp (-m * r) := by
  obtain ⟨B, hB⟩ := hbdd
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (1 / 2) le_rfl)
  obtain ⟨θ, hθdef⟩ : ∃ θ, θ = Real.exp (m * β) / 2 := ⟨_, rfl⟩
  have hθ1 : 0 < 1 - θ := by rw [hθdef]; linarith
  obtain ⟨K, hK⟩ : ∃ K, K = Real.exp m * B + |C| / (1 - θ) := ⟨_, rfl⟩
  have hKfix : θ * K + C ≤ K := by
    have h2 : (1 - θ) * (|C| / (1 - θ)) = |C| := mul_div_cancel₀ _ hθ1.ne'
    have h3 : 0 ≤ (1 - θ) * (Real.exp m * B) :=
      mul_nonneg hθ1.le (mul_nonneg (Real.exp_pos _).le hB0)
    have h4 := le_abs_self C
    rw [hK]
    nlinarith
  refine ⟨K, ?_⟩
  have hbase : ∀ r, 1 / 2 ≤ r → r < 1 → P r ≤ K * Real.exp (-m * r) := by
    intro r hr1 hr2
    have e1 : 1 ≤ Real.exp m * Real.exp (-m * r) := by
      rw [← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have e2 : B ≤ B * (Real.exp m * Real.exp (-m * r)) := le_mul_of_one_le_right hB0 e1
    have e3 : 0 ≤ |C| / (1 - θ) * Real.exp (-m * r) :=
      mul_nonneg (div_nonneg (abs_nonneg _) hθ1.le) (Real.exp_pos _).le
    have e4 : P r ≤ B := le_trans (le_abs_self _) (hB r hr1)
    rw [hK]
    nlinarith
  have hind : ∀ n : ℕ, ∀ r, 1 / 2 ≤ r → r < 1 + n * β → P r ≤ K * Real.exp (-m * r) := by
    intro n
    induction n with
    | zero =>
      intro r hr1 hr2
      exact hbase r hr1 (by simpa using hr2)
    | succ n ih =>
      intro r hr1 hr2
      rcases lt_or_ge r 1 with h | h
      · exact hbase r hr1 h
      · push_cast at hr2
        have hprev := ih (r - β) (by linarith) (by linarith)
        have hr := hrec r h
        have hexp : Real.exp (-m * (r - β)) = Real.exp (m * β) * Real.exp (-m * r) := by
          rw [← Real.exp_add]; ring_nf
        rw [hexp] at hprev
        have h5 : (θ * K + C) * Real.exp (-m * r) ≤ K * Real.exp (-m * r) :=
          mul_le_mul_of_nonneg_right hKfix (Real.exp_pos _).le
        rw [hθdef] at h5
        nlinarith
  intro r hr
  obtain ⟨n, hn⟩ := exists_nat_gt ((r - 1) / β)
  refine hind n r hr ?_
  rw [div_lt_iff₀ hβ0] at hn
  linarith

/-! ### Corollary 8.2 -/

theorem cor_8_2_nonconstant_proof (k : ℝ → ℝ) (m c ε : ℝ) (hm : 0 < m) (hc : 0 < c)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hk_cont : ContinuousOn k (Ici 0))
    (hgap : ∀ s, 0 < s → ∀ u, 0 ≤ u → k (s + u) ≤ Real.exp (-m * u) * k s)
    (hdrop : ∀ s, 0 < s → s ≤ 1 → c * s ^ (1 - ε) ≤ k 0 - k s) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ Real.exp (m * v) * k v < Real.exp (m * u) * k u := by
  by_contra hcon
  push Not at hcon
  have hdec : ∀ u v, 0 < u → u < v → Real.exp (m * v) * k v ≤ Real.exp (m * u) * k u := by
    intro u v hu huv
    have h := hgap u hu (v - u) (by linarith)
    rw [show u + (v - u) = v by ring] at h
    calc Real.exp (m * v) * k v ≤ Real.exp (m * v) * (Real.exp (-m * (v - u)) * k u) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = Real.exp (m * u) * k u := by
          rw [← mul_assoc, ← Real.exp_add, show m * v + -m * (v - u) = m * u by ring]
  obtain ⟨K, hK⟩ : ∃ K, K = Real.exp (m * 1) * k 1 := ⟨_, rfl⟩
  have hconst : ∀ s, 0 < s → Real.exp (m * s) * k s = K := by
    intro s hs
    rw [hK]
    rcases lt_trichotomy s 1 with h | h | h
    · exact le_antisymm (hcon s 1 hs h) (hdec s 1 hs h)
    · rw [h]
    · exact le_antisymm (hdec 1 s one_pos h) (hcon 1 s one_pos h)
  have hks : ∀ s, 0 < s → k s = K * Real.exp (-m * s) := by
    intro s hs
    rw [← hconst s hs]
    have h1 : Real.exp (m * s) * Real.exp (-m * s) = 1 := by
      rw [← Real.exp_add, show m * s + -m * s = 0 by ring, Real.exp_zero]
    linear_combination -(k s) * h1
  -- continuity at `0` from the right forces `k 0 = K`
  have hcont0 : Tendsto k (𝓝[>] 0) (𝓝 (k 0)) :=
    (hk_cont 0 (by simp)).mono Ioi_subset_Ici_self
  have hlim2 : Tendsto (fun s => K * Real.exp (-m * s)) (𝓝[>] 0) (𝓝 K) := by
    have hcts : Continuous fun s : ℝ => K * Real.exp (-m * s) := by fun_prop
    have h1 := hcts.tendsto 0
    simp only [mul_zero, Real.exp_zero, mul_one] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hk0 : k 0 = K := by
    have h2 : Tendsto k (𝓝[>] 0) (𝓝 K) :=
      hlim2.congr' (eventually_nhdsWithin_of_forall fun s hs => (hks s hs).symm)
    exact tendsto_nhds_unique hcont0 h2
  rcases le_or_gt K 0 with hKn | hKp
  · -- `K ≤ 0`: the drop at `s = 1` is nonpositive
    have hd := hdrop 1 one_pos le_rfl
    rw [hk0, hks 1 one_pos, Real.one_rpow] at hd
    have he : Real.exp (-m * 1) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_zero] at he
    nlinarith
  · -- `K > 0`: `c s^{1-ε} ≤ K m s` fails for small `s`
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), K * m * s ^ ε < c := by
      have h1 : Tendsto (fun s : ℝ => s ^ ε) (𝓝 0) (𝓝 0) := by
        have h := (Real.continuousAt_rpow_const 0 ε (Or.inr hε0.le)).tendsto
        simp only [Real.zero_rpow hε0.ne'] at h
        exact h
      have h2 : Tendsto (fun s : ℝ => K * m * s ^ ε) (𝓝 0) (𝓝 0) := by
        have h := h1.const_mul (K * m)
        rwa [mul_zero] at h
      exact eventually_nhdsWithin_of_eventually_nhds (h2.eventually (gt_mem_nhds hc))
    have hev2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s ≤ 1 :=
      eventually_mem_nhdsWithin.and
        (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos))
    obtain ⟨s, hs1, hs0, hs2⟩ := (hev.and hev2).exists
    have hd := hdrop s hs0 hs2
    rw [hk0, hks s hs0] at hd
    have hexp : -m * s + 1 ≤ Real.exp (-m * s) := Real.add_one_le_exp _
    have hsplit : s ^ (1 - ε) * s ^ ε = s := by
      rw [← Real.rpow_add hs0, sub_add_cancel, Real.rpow_one]
    have hp : 0 < s ^ (1 - ε) := Real.rpow_pos_of_pos hs0 _
    have hKm : K * (1 - Real.exp (-m * s)) ≤ K * (m * s) :=
      mul_le_mul_of_nonneg_left (by linarith) hKp.le
    have h3 : K * (m * s) = K * m * s ^ ε * s ^ (1 - ε) := by
      linear_combination (-(K * m)) * hsplit
    have h4 : K * m * s ^ ε * s ^ (1 - ε) < c * s ^ (1 - ε) :=
      mul_lt_mul_of_pos_right hs1 hp
    nlinarith

end IsingMag

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.MassLimit

/-!
# The sharp exponential bound (6.1)

For `0 < ν < m(t)` the pair covariance `K_h(x)`, `h = t / s_R`, is at most
`C A_R exp (-ν |x| / R)` for all `x` of Euclidean norm at least `R`, with `C` independent of `R`.

* `exists_two_shell_step`: the contraction over two shells, for all increasing functions.
* `exists_range_spin_far`: the range of a single far spin on a block of radius `a` has the factor
  `√(A_a / A_1)`.
* `exists_range_spin_decay`: the iteration of the contraction, which keeps this factor.
* `exists_range_origin_le`: (3.4) for a single site gives the factor a second time.
* `sharp_bound`: (6.1).
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β ε K Δ : ℝ}

/-! ### The contraction -/

/-- A quantity `f w` that is at most `B` at distance at least `ℓ` from `x`, and that contracts by
the factor `q` in steps of length `D` there. -/
theorem iterate_contraction_far {f : Site → ℝ} {x : Site} {q ℓ D B : ℝ} (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hf : ∀ w, ℓ ≤ siteNorm (x - w) → f w ≤ B)
    (hstep : ∀ w, ℓ ≤ siteNorm (x - w) → ∀ Y, 0 ≤ Y → (∀ z, siteNorm (z - w) ≤ D → f z ≤ Y) →
      f w ≤ q * Y) (k : ℕ) :
    ∀ w, ℓ + k * D ≤ siteNorm (x - w) → f w ≤ q ^ k * B := by
  induction k with
  | zero =>
    intro w hw
    rw [pow_zero, one_mul]
    exact hf w (by simpa using hw)
  | succ k ih =>
    intro w hw
    push_cast at hw
    have hkD : 0 ≤ (k : ℝ) * D := mul_nonneg (Nat.cast_nonneg k) hD
    have h1 := hstep w (by nlinarith) (q ^ k * B) (by positivity) fun z hz => ih z (by
      have h2 := siteNorm_triangle x z w
      nlinarith)
    exact h1.trans (le_of_eq (by rw [pow_succ]; ring))

/-- **The contraction over two shells**, for all increasing functions of spins at distance at least
`2 r R` from the centre `w`. -/
theorem exists_two_shell_step (hin : CriticalInputs Δ) {t m lam : ℝ} (hlam : 0 < lam)
    (hpinned : PinnedDecay t m lam) {ν : ℝ} (hν0 : 0 < ν) (hν : ν < m) (r₀ : ℝ) :
    ∃ r ρ : ℝ, r₀ < r ∧ 1 < r ∧ 0 < ρ ∧ ∀ᶠ R : ℝ in atTop,
      ∀ F : (Site → Bool) → ℝ, Continuous F → Monotone F → ∀ w : Site,
        DependsOn F {x : Site | 2 * (r * R) ≤ siteNorm (x - w)} → ∀ Y, 0 ≤ Y →
        (∀ z, siteNorm (z - w) ≤ (1 + 2 * ρ) * (r * R) →
          stateRange criticalCoupling (magField t R) (closedCube z (blockRadius lam R)) F ≤ Y) →
        stateRange criticalCoupling (magField t R) (closedCube w (blockRadius lam R)) F
          ≤ Real.exp (-(ν * (1 + 2 * ρ) * r)) * Y := by
  have hβ := criticalCoupling_nonneg
  have hplus := tendsto_plusMean hβ hin.limit.toZeroFieldMoments hin.plus
  obtain ⟨C, hC, hdecay⟩ := hpinned
  -- the width of the gap between the shells
  obtain ⟨ρ, hρ, hρ8, hρν⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ ν * (1 + 2 * ρ) < m := by
    have h1 : 0 < (m - ν) / (4 * ν) := div_pos (by linarith) (by positivity)
    refine ⟨min (1 / 8) ((m - ν) / (4 * ν)), lt_min (by norm_num) h1, min_le_left _ _, ?_⟩
    have h2 : ν * min (1 / 8) ((m - ν) / (4 * ν)) ≤ (m - ν) / 4 := by
      calc ν * min (1 / 8) ((m - ν) / (4 * ν)) ≤ ν * ((m - ν) / (4 * ν)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hν0.le
        _ = (m - ν) / 4 := by field_simp
    nlinarith
  obtain ⟨c, hc, hodds⟩ := exists_shell_odds hin.odds hρ
  -- the radius `r`
  set G : ℝ := 2 * (Real.exp c * (Real.exp c - 1)) with hG
  have hG0 : 0 ≤ G := by
    have : 0 ≤ Real.exp c - 1 := by linarith [Real.add_one_le_exp c]
    positivity
  obtain ⟨r, hr, hrA⟩ := exists_large_radius (A := (40 / lam) ^ 6 * (2 * C) * G)
    (κ := m - ν * (1 + 2 * ρ)) (by linarith) (max r₀ (max 1 (2 * lam)))
  have hr1 : 1 < r := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hr
  have hrlam : 2 * lam < r := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hr
  have hr0 : 0 < r := by linarith
  refine ⟨r, ρ, (le_max_left _ _).trans_lt hr, hr1, hρ, ?_⟩
  set N : ℝ := (40 * r / lam) ^ 3 with hN
  have hN0 : 0 ≤ N := by positivity
  set q : ℝ := Real.exp (-(ν * (1 + 2 * ρ) * r)) with hq
  have hcontr : N * (2 * (C * Real.exp (-(m * r)))) * (N * G) ≤ q := by
    have h1 : Real.exp (-(m * r)) = Real.exp (-((m - ν * (1 + 2 * ρ)) * r)) * q := by
      rw [hq, ← Real.exp_add]; congr 1; ring
    calc N * (2 * (C * Real.exp (-(m * r)))) * (N * G)
        = (40 / lam) ^ 6 * (2 * C) * G * r ^ 6 * Real.exp (-((m - ν * (1 + 2 * ρ)) * r)) * q := by
          rw [h1, hN]; ring
      _ ≤ 1 * q := mul_le_mul_of_nonneg_right hrA (Real.exp_pos _).le
      _ = q := one_mul q
  filter_upwards [hdecay r hr1.le, eventually_ge_atTop 1, eventually_ge_atTop (2 / (ρ * r)),
    eventually_ge_atTop (1 / lam)] with R hRdecay hR1 hRρ hRlam
  have hR0 : 0 < R := by linarith
  set T : ℝ := r * R with hT
  have hT1 : 1 ≤ T := by nlinarith
  have hρT : 2 ≤ ρ * T := by
    rw [div_le_iff₀ (by positivity)] at hRρ
    calc 2 ≤ R * (ρ * r) := hRρ
      _ = ρ * T := by rw [hT]; ring
  -- the radius of the blocks
  set a : ℕ := blockRadius lam R with ha
  have hlamR : 1 ≤ lam * R := by
    rw [div_le_iff₀ hlam] at hRlam; linarith
  have ha1 : 1 ≤ a := Nat.le_floor (by exact_mod_cast hlamR)
  have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have haR : (a : ℝ) ≤ lam * R := Nat.floor_le (by linarith)
  have haR' : lam * R / 2 ≤ a := by
    have : lam * R < a + 1 := Nat.lt_floor_add_one _
    linarith
  have haT : 2 * (a : ℝ) < T := by
    calc 2 * (a : ℝ) ≤ 2 * lam * R := by linarith
      _ < r * R := mul_lt_mul_of_pos_right hrlam hR0
  have hT2 : (1 + ρ) * T = T + ρ * T := by ring
  have hρT8 : ρ * T ≤ T / 8 := by nlinarith
  intro F hF hmono w hdep Y hY0 hY
  have h1 := stateRange_le_inner hβ hplus (t / criticalScale R) (w := w) (N := N)
    (δ := C * Real.exp (-(m * r))) ha1 haT (by positivity) hRdecay
    (card_shellPatches_le hlam hr0 ha1 haR' (by linarith) (by linarith)) hF hmono
    (dependsOn_mono_set (fun y hy => by
      have h2 : 2 * T ≤ siteNorm (y - w) := hy
      show T ≤ siteNorm (y - w)
      linarith) hdep)
  have h2 := stateRange_le_outer hβ hplus (magField t R) (w := w) (s := T + 1)
    (s' := (1 + ρ) * T) (N := N) (Y := Y) ha1 (by linarith) hc (hodds w T hT1 hρT)
    (card_shellPatches_le hlam hr0 ha1 haR' (by linarith) (by linarith)) hF hmono
    (dependsOn_mono_set (fun y hy => by
      have h2 : 2 * T ≤ siteNorm (y - w) := hy
      show (1 + ρ) * T ≤ siteNorm (y - w)
      linarith) hdep) hY0 fun z hz => hY z (by
        have h3 := (mem_euclidShell.mp hz).2
        have h4 : (1 + 2 * ρ) * T = T + ρ * T + ρ * T := by ring
        linarith)
  calc _ ≤ _ := h1
    _ ≤ N * (2 * (C * Real.exp (-(m * r)))) * (N * G * Y) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = N * (2 * (C * Real.exp (-(m * r)))) * (N * G) * Y := by ring
    _ ≤ q * Y := mul_le_mul_of_nonneg_right hcontr hY0

/-! ### The range of a single spin -/

/-- The range is additive in the function. -/
theorem stateRange_add (β : ℝ) (g : Site → ℝ) (B : Finset Site) {F G : (Site → Bool) → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    stateRange β g B (fun σ => F σ + G σ) = stateRange β g B F + stateRange β g B G := by
  have hFi := integrable_of_continuous hF (fieldState β g : Measure (Site → Bool))
  have hGi := integrable_of_continuous hG (fieldState β g : Measure (Site → Bool))
  simp only [stateRange, pinnedRange]
  rw [integral_add hFi.integrableOn hGi.integrableOn,
    integral_add hFi.integrableOn hGi.integrableOn, add_div, add_div]
  ring

/-- A spin is the sum of the two signed indicators of its values. -/
theorem spin_eq_signedAgree_add (x : Site) : (fun σ : Site → Bool => spin (σ x))
    = fun σ => signedAgree {x} true σ + signedAgree {x} false σ := by
  funext σ
  simp only [signedAgree, Finset.coe_singleton, agreeOn_singleton]
  cases σ x <;> simp [spin]

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- Bounded odds bound the range of a single spin. -/
theorem stateRange_spin_le_odds (g : Site → ℝ) {x : Site} {Q : Finset Site} (hxQ : Disjoint {x} Q)
    {b : ℝ} (hb0 : 0 ≤ b) (hb : OddsBound β {x} Q b) :
    stateRange β g Q (fun σ => spin (σ x)) ≤ 4 * (Real.exp b * (Real.exp b - 1)) := by
  have hE : 0 ≤ Real.exp b * (Real.exp b - 1) :=
    mul_nonneg (Real.exp_pos b).le (by linarith [Real.add_one_le_exp b])
  have hone : ∀ e : Bool,
      stateRange β g Q (signedAgree {x} e) ≤ 2 * (Real.exp b * (Real.exp b - 1)) := fun e => by
    refine (stateRange_signedAgree_le hβ hplus g hxQ hb e).trans ?_
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [stateExpect_agreeOn_eq]
    exact measureReal_le_one
  rw [spin_eq_signedAgree_add, stateRange_add β g Q (continuous_signedAgree _ _)
    (continuous_signedAgree _ _)]
  linarith [hone true, hone false]

/-- **The first factor.**  The range of a spin on a far block of radius `a` is at most a constant
times `√(A_a / A_1)`. -/
theorem exists_range_spin_far (hA : AvgBounds β ε K) (hodds : ConditionalOdds β (avg β)) :
    ∃ κ B : ℝ, 0 < κ ∧ 0 < B ∧ ∀ (g : Site → ℝ) (x z : Site) (a : ℕ), 1 ≤ a →
      κ * a ≤ siteNorm (x - z) →
        stateRange β g (closedCube z a) (fun σ => spin (σ x)) ≤ B * √(avg β a / avg β 1) := by
  obtain ⟨K₂, C₁, hK₂, hC₁, hext⟩ := exists_exterior_odds hA hβ hodds
  have hK := hA.K_pos hβ
  refine ⟨2 * (K₂ + 3), 4 * (Real.exp (C₁ * K) * (C₁ * Real.exp (C₁ * K))), by positivity,
    by positivity, fun g x z a ha hxz => ?_⟩
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hdist : ((K₂ : ℝ) + 3) * a ≤ dist x z := by
    have := siteNorm_le_dist x z
    linarith
  set q : ℝ := √(avg β a / avg β 1) with hq
  have hfac : IsExteriorFactor β (({x} : Finset Site) : Set Site) a q :=
    Or.inr ⟨x, 1, le_rfl, ha, fun u hu => by
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hu
      rw [hu, dist_self]
      exact Nat.cast_nonneg _, hq⟩
  obtain ⟨hq0, hqK⟩ := hfac.bounds hA hβ
  have hU : ∀ u ∈ ({x} : Finset Site), ((K₂ : ℝ) + 3) * a ≤ dist u z := fun u hu => by
    rw [Finset.mem_singleton.mp hu]; exact hdist
  have hdisj : Disjoint ({x} : Finset Site) (closedCube z a) := by
    refine (disjoint_of_dist (x := z) (a := a) (fun y hy => mem_closedCube.mp hy) hU ?_).symm
    have : (0 : ℝ) ≤ K₂ := Nat.cast_nonneg _
    nlinarith
  have hb0 : 0 ≤ C₁ * q := by positivity
  refine (stateRange_spin_le_odds hβ hplus g hdisj hb0 (hext {x} a q z ha hfac hU)).trans ?_
  have hbK : Real.exp (C₁ * q) ≤ Real.exp (C₁ * K) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hqK hC₁.le)
  have h1 : Real.exp (C₁ * q) - 1 ≤ C₁ * q * Real.exp (C₁ * q) := by
    have h2 := Real.add_one_le_exp (-(C₁ * q))
    have h3 : Real.exp (C₁ * q) * Real.exp (-(C₁ * q)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (C₁ * q)]
  have h0 : 0 ≤ Real.exp (C₁ * q) - 1 := by linarith [Real.add_one_le_exp (C₁ * q)]
  calc 4 * (Real.exp (C₁ * q) * (Real.exp (C₁ * q) - 1))
      ≤ 4 * (Real.exp (C₁ * K) * (C₁ * q * Real.exp (C₁ * K))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul hbK (h1.trans (mul_le_mul_of_nonneg_left hbK hb0)) h0 (Real.exp_pos _).le
    _ = _ := by ring

/-- **The second factor.**  (3.4) for the single site `0`: the range of a far spin over the two
values of the spin at `0` is at most a constant times `√(A_a / A_1)` times its ranges on the blocks
of radius `a` with centres at distance `3 a`. -/
theorem exists_range_origin_le (hA : AvgBounds β ε K) (hodds : ConditionalOdds β (avg β)) :
    ∃ (n : ℕ) (C : ℝ), 0 < C ∧ ∀ (h : ℝ) (x : Site) (a : ℕ) (Y : ℝ), n ≤ a → 1 ≤ a →
      8 * (a : ℝ) < dist x 0 → 0 ≤ Y →
      (∀ z : Site, dist z 0 = 3 * (a : ℝ) →
        stateRange β (constField h) (closedCube z a) (fun σ => spin (σ x)) ≤ Y) →
      stateRange β (constField h) (closedCube 0 0) (fun σ => spin (σ x))
        ≤ C * √(avg β a / avg β 1) * Y := by
  obtain ⟨K₀, C, c, hK₀, hC, -, hshell, hfar⟩ := exists_odds_bounds hA hβ hodds
  have hK := hA.K_pos hβ
  obtain ⟨n, hn⟩ := exists_nat_gt K₀
  have hn1 : (1 : ℝ) < n := hK₀.trans_lt hn
  have hn0 : 0 < n := by exact_mod_cast zero_lt_one.trans hn1
  refine ⟨n, 2 * Real.exp c * Real.exp (C * K) * C * √K * (24 * n) ^ 3, by positivity,
    fun h x a Y hna ha hx hY0 hY => ?_⟩
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  -- the side of the patches
  set d : ℕ := a / n with hd
  have hd1 : 1 ≤ d := (Nat.one_le_div_iff hn0).mpr hna
  have hda : d ≤ a := Nat.div_le_self a n
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hnd : (n : ℝ) * d ≤ a := by exact_mod_cast Nat.mul_div_le a n
  have hand : (a : ℝ) ≤ 2 * n * d := by
    have h1 : a < n * (d + 1) := by
      rw [mul_comm]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hn0
    have h2 : (a : ℝ) < n * (d + 1) := by exact_mod_cast h1
    have h3 : (n : ℝ) ≤ n * d := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd1)
    linarith
  have hK₀d : K₀ * d < a := (mul_lt_mul_of_pos_right hn hd0).trans_le hnd
  have hA1 := avg_pos hβ (le_refl 1)
  have hAa := avg_pos hβ ha
  have hAd := avg_pos hβ hd1
  have hcont := continuous_spin_apply x
  have hmono := spin_monotone x
  have hloc : IsLocal fun σ : Site → Bool => spin (σ x) :=
    isLocal_of_dependsOn (A := {x}) (by rw [Finset.coe_singleton]; exact dependsOn_spin x)
  have hmain := stateRange_le_shell hβ hplus hA hC hshell hfar h (x := 0) (a := 1) (L := a) (d := d)
    (v := 3 * a) le_rfl ha hd1 hK₀d hda le_rfl (by omega) (closedCube_mono 0 (Nat.zero_le 1)) hloc
    hmono (dependsOn_mono_set (fun y hy hy' => by
      rw [Set.mem_singleton_iff.mp hy] at hy'
      have h1 := mem_closedCube.mp (mem_coe.mp hy')
      push_cast at h1
      linarith) (dependsOn_spin x))
  -- the number of patches
  have hsum : ∑ k ∈ shellKeys 0 d (3 * a), stateRange β (constField h) (patch 0 d (3 * a) k)
      (fun σ => spin (σ x)) ≤ (24 * n) ^ 3 * Y := by
    refine (Finset.sum_le_sum fun k hk => (stateRange_mono hβ hplus (constField h)
      ((patch_subset_closedCube hd1 hk).trans (closedCube_mono _ hda)) hcont hmono).trans
        (hY _ (by rw [dist_patchCentre hk]; push_cast; ring))).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ((card_shellKeys_le hd1 (by omega)).trans ?_) hY0
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    rw [div_le_iff₀ hd0]
    push_cast
    linarith
  -- the averages
  have hratio : avg β a / √(avg β 1 * avg β d) ≤ √K * √(avg β a / avg β 1) := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hA1 hAd)), ← Real.sqrt_mul hK.le,
      ← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := hA.avg_le hβ hd1 hda
    calc avg β a ^ 2 = avg β a * avg β a := sq _
      _ ≤ avg β a * (K * avg β d) := mul_le_mul_of_nonneg_left h1 hAa.le
      _ = _ := by field_simp
  have hs0 : 0 ≤ ∑ k ∈ shellKeys 0 d (3 * a), stateRange β (constField h) (patch 0 d (3 * a) k)
      (fun σ => spin (σ x)) :=
    Finset.sum_nonneg fun k _ => stateRange_nonneg hβ hplus _ _ hcont hmono
  refine hmain.trans ?_
  calc _ ≤ 2 * Real.exp c * Real.exp (C * K) * C * (√K * √(avg β a / avg β 1))
        * ((24 * n) ^ 3 * Y) := by gcongr
    _ = _ := by ring

end State

/-! ### Exponential decay with the first factor -/

/-- The range of the spin at `x` on the block of radius `lam R` about `z`. -/
theorem exists_range_spin_decay (hin : CriticalInputs Δ) {t m lam : ℝ} (hlam : 0 < lam)
    (hpinned : PinnedDecay t m lam) {ν : ℝ} (hν0 : 0 < ν) (hν : ν < m) (r₀ : ℝ) :
    ∃ r C : ℝ, r₀ < r ∧ 1 < r ∧ 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ x z : Site,
      2 * (r * R) ≤ siteNorm (x - z) →
        stateRange criticalCoupling (magField t R) (closedCube z (blockRadius lam R))
            (fun σ => spin (σ x))
          ≤ C * √(avg criticalCoupling (blockRadius lam R) / avg criticalCoupling 1)
            * Real.exp (-(ν * siteNorm (x - z) / R)) := by
  have hβ := criticalCoupling_nonneg
  obtain ⟨hplus, ε, K, hA⟩ := hin.basic
  obtain ⟨κ, B, hκ, hB, hfar⟩ := exists_range_spin_far hβ hplus hA hin.odds
  obtain ⟨r, ρ, hr, hr1, hρ, hstep⟩ :=
    exists_two_shell_step hin hlam hpinned hν0 hν (max r₀ (κ * lam))
  have hr0 : 0 < r := by linarith
  have hrκ : κ * lam < r := (le_max_right _ _).trans_lt hr
  refine ⟨r, B * Real.exp (ν * (3 + 2 * ρ) * r), (le_max_left _ _).trans_lt hr, hr1,
    by positivity, ?_⟩
  filter_upwards [hstep, eventually_ge_atTop 1, eventually_ge_atTop (1 / lam)]
    with R hRstep hR1 hRlam
  intro x z hxz
  have hR0 : 0 < R := by linarith
  set T : ℝ := r * R with hT
  have hT0 : 0 < T := by positivity
  set a : ℕ := blockRadius lam R with ha
  have hlamR : 1 ≤ lam * R := by
    rw [div_le_iff₀ hlam] at hRlam; linarith
  have ha1 : 1 ≤ a := Nat.le_floor (by exact_mod_cast hlamR)
  have haR : (a : ℝ) ≤ lam * R := Nat.floor_le (by linarith)
  have hκa : κ * a ≤ T := by
    calc κ * a ≤ κ * (lam * R) := mul_le_mul_of_nonneg_left haR hκ.le
      _ = κ * lam * R := by ring
      _ ≤ r * R := mul_le_mul_of_nonneg_right hrκ.le hR0.le
  set S : ℝ := √(avg criticalCoupling a / avg criticalCoupling 1) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  set f : Site → ℝ := fun w =>
    stateRange criticalCoupling (magField t R) (closedCube w a) fun σ => spin (σ x) with hf
  set q : ℝ := Real.exp (-(ν * (1 + 2 * ρ) * r)) with hq
  set D : ℝ := (1 + 2 * ρ) * T with hD
  have hD0 : 0 < D := by positivity
  have hiter := iterate_contraction_far (f := f) (x := x) (q := q) (ℓ := 2 * T) (D := D)
    (B := B * S) (Real.exp_pos _).le hD0.le (by positivity)
    (fun w hw => hfar (magField t R) x w a ha1 (by linarith)) fun w hw Y hY0 hY =>
      hRstep _ (continuous_spin_apply x) (spin_monotone x) w
        (dependsOn_mono_set (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hw)
          (dependsOn_spin x)) Y hY0 hY
  -- the number of steps
  set s : ℝ := siteNorm (x - z) with hs
  set k : ℕ := ⌊(s - 2 * T) / D⌋₊ with hk
  have hk1 : s - 2 * T < (k + 1) * D := by
    rw [← div_lt_iff₀ hD0]; exact Nat.lt_floor_add_one _
  have hk2 : (k : ℝ) * D ≤ s - 2 * T := by
    rw [← le_div_iff₀ hD0]; exact Nat.floor_le (div_nonneg (by linarith) hD0.le)
  have hfk : f z ≤ q ^ k * (B * S) := hiter k z (by linarith)
  have hqk : q ^ k ≤ Real.exp (ν * (3 + 2 * ρ) * r) * Real.exp (-(ν * s / R)) := by
    rw [hq, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : s / R ≤ 2 * r + (k + 1) * ((1 + 2 * ρ) * r) := by
      rw [div_le_iff₀ hR0]
      calc s ≤ 2 * T + (k + 1) * D := by linarith
        _ = (2 * r + (k + 1) * ((1 + 2 * ρ) * r)) * R := by rw [hD, hT]; ring
    have h2 := mul_le_mul_of_nonneg_left h1 hν0.le
    rw [mul_div_assoc]
    linarith
  calc f z ≤ q ^ k * (B * S) := hfk
    _ ≤ Real.exp (ν * (3 + 2 * ρ) * r) * Real.exp (-(ν * s / R)) * (B * S) :=
        mul_le_mul_of_nonneg_right hqk (by positivity)
    _ = B * Real.exp (ν * (3 + 2 * ρ) * r) * S * Real.exp (-(ν * s / R)) := by ring

/-! ### The bound (6.1) -/

/-- The average at a fixed multiple of `R` is at most a constant times `A_R`. -/
theorem exists_avg_blockRadius_le (hβ : 0 ≤ β) (hA : AvgBounds β ε K) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → 1 ≤ lam * R → avg β (blockRadius lam R) ≤ C * ravg β R := by
  have hK := hA.K_pos hβ
  refine ⟨8 * (16 * K + 32 * K * (1 / lam) ^ 2), by positivity, fun R hR hlamR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hB := ravg_pos hβ hR
  have h1 : ravg β (lam * R) ≤ (16 * K + 32 * K * (1 / lam) ^ 2) * ravg β R := by
    rw [add_mul]
    have h16 : 0 ≤ 16 * K * ravg β R := by positivity
    have h32 : 0 ≤ 32 * K * (1 / lam) ^ 2 * ravg β R := by positivity
    rcases le_total R (lam * R) with h | h
    · exact (hA.ravg_le hβ hR h).trans (le_add_of_nonneg_right h32)
    · have h2 := hA.ravg_growth hβ hlamR h
      have h3 : R / (lam * R) = 1 / lam := by field_simp
      rw [h3] at h2
      exact h2.trans (le_add_of_nonneg_left h16)
  calc avg β (blockRadius lam R) ≤ 8 * ravg β (lam * R) := avg_le_ravg hβ hlamR
    _ ≤ 8 * ((16 * K + 32 * K * (1 / lam) ^ 2) * ravg β R) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = _ := by ring

/-- (6.1) at distances of order `R`, a consequence of (1.3). -/
theorem exists_near_bound (hin : CriticalInputs Δ) {t : ℝ} (ht : 0 < t) {ν : ℝ} (hν0 : 0 < ν)
    (l : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ x : Site,
      R ≤ siteNorm x → siteNorm x ≤ l * R →
        stateCov (t / criticalScale R) x
          ≤ C * realAverage criticalCorr R * Real.exp (-(ν * siteNorm x / R)) := by
  have hβ := criticalCoupling_nonneg
  obtain ⟨hplus, ε, K, hA⟩ := hin.basic
  have hK := hA.K_pos hβ
  have habs : |t| = t := abs_of_pos ht
  obtain ⟨c, C, R₀, hc, hC, hpair⟩ := pair_bounds hin (pair_decay hin) t t ht le_rfl
  refine ⟨C * (128 * K) * Real.exp (ν * l), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop 1] with R hR hR1 x hx hxl
  have hR0 : 0 < R := by linarith
  have hup := (hpair t R habs.ge habs.le hR x).2
  set p : ℝ := min (max 1 ‖x‖) R with hp
  have hp1 : 1 ≤ p := le_min (le_max_left _ _) hR1
  have hpR : p ≤ R := min_le_right _ _
  have hpR' : R / 2 ≤ p := by
    have h1 := siteNorm_le_two_mul x
    exact le_min (le_trans (by linarith) (le_max_right _ _)) (by linarith)
  have hB := ravg_pos hβ hR1
  have hBp := ravg_pos hβ hp1
  have hgrow : ravg criticalCoupling p ≤ 128 * K * ravg criticalCoupling R := by
    refine (hA.ravg_growth hβ hp1 hpR).trans (mul_le_mul_of_nonneg_right ?_ hB.le)
    have h1 : R / p ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : (R / p) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  have hone : Real.exp (-(c * max 1 ‖x‖ / R)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)
    have : 0 < max 1 ‖x‖ := lt_max_of_lt_left one_pos
    positivity
  have hexp : 1 ≤ Real.exp (ν * l) * Real.exp (-(ν * siteNorm x / R)) := by
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have h1 : siteNorm x / R ≤ l := (div_le_iff₀ hR0).mpr hxl
    have h2 := mul_le_mul_of_nonneg_left h1 hν0.le
    rw [mul_div_assoc]
    linarith
  change stateCov (t / criticalScale R) x
    ≤ C * (128 * K) * Real.exp (ν * l) * ravg criticalCoupling R
      * Real.exp (-(ν * siteNorm x / R))
  calc stateCov (t / criticalScale R) x
      ≤ C * ravg criticalCoupling p * Real.exp (-(c * max 1 ‖x‖ / R)) := hup
    _ ≤ C * ravg criticalCoupling p := mul_le_of_le_one_right (by positivity) hone
    _ ≤ C * (128 * K * ravg criticalCoupling R) := mul_le_mul_of_nonneg_left hgrow hC.le
    _ ≤ C * (128 * K * ravg criticalCoupling R)
          * (Real.exp (ν * l) * Real.exp (-(ν * siteNorm x / R))) :=
        le_mul_of_one_le_right (by positivity) hexp
    _ = _ := by ring

/-- (6.1), for positive `t`. -/
theorem sharp_bound_pos (hin : CriticalInputs Δ) {t : ℝ} (ht : 0 < t) {m : ℝ}
    (hgap : HasMassGap (magneticLimit t) m) {ν : ℝ} (hν0 : 0 < ν) (hν : ν < m) :
    ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ x : Site, R ≤ siteNorm x →
      stateCov (t / criticalScale R) x
        ≤ C * realAverage criticalCorr R * Real.exp (-(ν * siteNorm x / R)) := by
  have hβ := criticalCoupling_nonneg
  obtain ⟨hplus, ε, K, hA⟩ := hin.basic
  have hm : 0 < m := hν0.trans hν
  obtain ⟨lam, hlam, hpinned⟩ := exists_pinned_decay hin ht hm fun lam h0 h1 =>
    block_decay hin ht hm hgap h0 h1
  obtain ⟨r, C₁, hr, hr1, hC₁, hdecay⟩ :=
    exists_range_spin_decay hin hlam hpinned hν0 hν (4 * lam)
  obtain ⟨n, C₂, hC₂, horigin⟩ := exists_range_origin_le hβ hplus hA hin.odds
  obtain ⟨C₃, hC₃, havg⟩ := exists_avg_blockRadius_le hβ hA hlam
  obtain ⟨C₄, hC₄, hnear⟩ := exists_near_bound hin ht hν0 (4 * r)
  have hA1 := avg_pos hβ (le_refl 1)
  set C₅ : ℝ := C₂ * C₁ * Real.exp (ν * (6 * lam)) * (C₃ / avg criticalCoupling 1) with hC₅
  have hC₅0 : 0 < C₅ := by positivity
  refine ⟨C₄ + C₅, ?_⟩
  filter_upwards [hdecay, hnear, eventually_ge_atTop 1, eventually_ge_atTop (1 / lam),
    eventually_ge_atTop ((n + 1) / lam)] with R hRdecay hRnear hR1 hRlam hRn x hx
  have hR0 : 0 < R := by linarith
  have hB := ravg_pos hβ hR1
  set E : ℝ := Real.exp (-(ν * siteNorm x / R)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  change stateCov (t / criticalScale R) x ≤ (C₄ + C₅) * ravg criticalCoupling R * E
  have hsplit : (C₄ + C₅) * ravg criticalCoupling R * E
      = C₄ * ravg criticalCoupling R * E + C₅ * ravg criticalCoupling R * E := by ring
  rw [hsplit]
  rcases le_total (siteNorm x) (4 * r * R) with hcase | hcase
  · exact (hRnear x hx hcase).trans (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  -- the radius of the blocks
  set a : ℕ := blockRadius lam R with ha
  have hlamR : 1 ≤ lam * R := by
    rw [div_le_iff₀ hlam] at hRlam; linarith
  have ha1 : 1 ≤ a := Nat.le_floor (by exact_mod_cast hlamR)
  have hna : n ≤ a := Nat.le_floor (by
    rw [div_le_iff₀ hlam] at hRn
    linarith)
  have haR : (a : ℝ) ≤ lam * R := Nat.floor_le (by linarith)
  have hlr : 4 * (lam * R) < r * R := by
    calc 4 * (lam * R) = 4 * lam * R := by ring
      _ < r * R := mul_lt_mul_of_pos_right hr hR0
  have hcase' : 4 * (r * R) ≤ siteNorm x := by linarith
  set S : ℝ := √(avg criticalCoupling a / avg criticalCoupling 1) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hAa := avg_pos hβ ha1
  have hfar : 8 * (a : ℝ) < dist x 0 := by
    have h1 := siteNorm_le_two_mul x
    rw [dist_zero_right]
    linarith
  have hrange := horigin (t / criticalScale R) x a (C₁ * S * (Real.exp (ν * (6 * lam)) * E)) hna ha1
    hfar (by positivity) fun z hz => by
      have hz6 : siteNorm z ≤ 6 * (lam * R) := by
        have h1 := siteNorm_le_two_mul z
        rw [dist_zero_right] at hz
        linarith
      have hxz : siteNorm x - 6 * (lam * R) ≤ siteNorm (x - z) := by
        have h1 := siteNorm_triangle x z 0
        rw [sub_zero, sub_zero] at h1
        linarith
      refine (hRdecay x z (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hE, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : siteNorm x / R ≤ siteNorm (x - z) / R + 6 * lam := by
        rw [div_add' _ _ _ hR0.ne']
        exact div_le_div_of_nonneg_right (by linarith) hR0.le
      have h2 := mul_le_mul_of_nonneg_left h1 hν0.le
      rw [mul_div_assoc, mul_div_assoc]
      linarith
  have hSsq : S * S ≤ C₃ / avg criticalCoupling 1 * ravg criticalCoupling R := by
    rw [hS, Real.mul_self_sqrt (by positivity), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (havg R hR1 hlamR) hA1.le
  rw [stateCov_eq]
  calc pairCov criticalCoupling (t / criticalScale R) x
      ≤ |pairCov criticalCoupling (t / criticalScale R) x| := le_abs_self _
    _ ≤ _ := abs_pairCov_le_range hβ hplus (t / criticalScale R) x 0
    _ ≤ C₂ * S * (C₁ * S * (Real.exp (ν * (6 * lam)) * E)) := hrange
    _ = C₂ * C₁ * Real.exp (ν * (6 * lam)) * (S * S) * E := by ring
    _ ≤ C₂ * C₁ * Real.exp (ν * (6 * lam))
          * (C₃ / avg criticalCoupling 1 * ravg criticalCoupling R) * E := by gcongr
    _ = C₅ * ravg criticalCoupling R * E := by rw [hC₅]; ring

/-- **The sharp exponential bound (6.1).** -/
theorem sharp_bound (hin : CriticalInputs Δ) {t : ℝ} (ht : t ≠ 0) {m : ℝ}
    (hgap : HasMassGap (magneticLimit t) m) {ν : ℝ} (hν0 : 0 < ν) (hν : ν < m) :
    ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ x : Site, R ≤ siteNorm x →
      stateCov (t / criticalScale R) x
        ≤ C * realAverage criticalCorr R * Real.exp (-(ν * siteNorm x / R)) := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have h1 := sharp_bound_pos hin (neg_pos.mpr hneg)
      (HasMassGap.reverse (spin_reversal hin t) hgap) hν0 hν
    simpa only [neg_div, stateCov_neg hin.basic.1] using h1
  · exact sharp_bound_pos hin hpos hgap hν0 hν

end IsingMag

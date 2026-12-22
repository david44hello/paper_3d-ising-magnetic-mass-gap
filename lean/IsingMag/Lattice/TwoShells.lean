-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.BlockSteps
public import IsingMag.Lattice.RevealExchange

/-!
# Propagation over two shells (Section 6.3)

`F` is an increasing function of finitely many spins far from the centre `w`.

* `stateRange_le_inner`: on the inner shell the roles are exchanged, and the decay (6.3) of the
  normalized indicators bounds the range of `F` on a block by its range on a ball.
* `stateRange_le_outer`: on the outer shell the odds are bounded, and the range of `F` on the ball is
  at most a constant times its ranges on blocks with centres on that shell.
* `rate_below`: the two bounds give a contraction, and its iteration gives exponential decay of the
  pair covariance at every rate below the rate `m` of (6.3).
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

/-! ### Geometry -/

theorem dist_le_siteNorm (y w : Site) : dist y w ≤ siteNorm (y - w) := by
  rw [dist_eq_norm]; exact norm_le_siteNorm _

theorem siteNorm_le_dist (y w : Site) : siteNorm (y - w) ≤ 2 * dist y w := by
  rw [dist_eq_norm]; exact siteNorm_le_two_mul _

theorem siteNorm_triangle (x y z : Site) : siteNorm (x - z) ≤ siteNorm (x - y) + siteNorm (y - z) := by
  have h := siteNorm_add_le (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h

/-- The number of patches of side `a` on a shell of radius `s`, when `a` and `s` have the orders
`lam R` and `r R`. -/
theorem card_shellPatches_le {a : ℕ} {w : Site} {lam r R s : ℝ} (hlam : 0 < lam) (hr : 0 < r)
    (ha1 : 1 ≤ a) (ha : lam * R / 2 ≤ a) (has : (a : ℝ) ≤ s) (hs : s + 2 ≤ 4 * (r * R)) :
    ((setKeys a (euclidShell w s)).card : ℝ) ≤ (40 * r / lam) ^ 3 := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  have hs1 : 0 ≤ s + 1 := by linarith
  set M : ℕ := ⌈s + 1⌉₊ with hM
  have hM1 : s + 1 ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < s + 1 + 1 := Nat.ceil_lt_add_one hs1
  have haM : a ≤ M := by
    have : (a : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hsub : euclidShell w s ⊆ closedCube w M := fun y hy => by
    have h1 := (mem_euclidShell.mp hy).2
    exact mem_closedCube.mpr ((dist_le_siteNorm y w).trans (by linarith))
  refine (card_setKeys_le ha1 haM hsub).trans ?_
  have h2 : 5 * (M : ℝ) / a ≤ 40 * r / lam := by
    rw [div_le_div_iff₀ ha0 hlam]
    calc 5 * (M : ℝ) * lam ≤ 5 * (4 * (r * R)) * lam := by
          refine mul_le_mul_of_nonneg_right ?_ hlam.le
          linarith
      _ = 40 * r * (lam * R / 2) := by ring
      _ ≤ 40 * r * a := mul_le_mul_of_nonneg_left ha (by positivity)
  exact pow_le_pow_left₀ (by positivity) h2 3

/-- **Bounded odds between a ball and the outer shell.** -/
theorem exists_shell_odds {β : ℝ} {A : ℕ → ℝ} (hodds : ConditionalOdds β A) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (w : Site) (T : ℝ), 1 ≤ T → 2 ≤ ρ * T →
      OddsBound β (euclidBall w (T + 1)) (euclidShell w ((1 + ρ) * T)) c := by
  obtain ⟨C, hC⟩ := hodds.bounded_ratio (ρ / 4) 6 (by positivity) (by norm_num)
  refine ⟨max C 0, le_max_right _ _, fun w T hT hρT Λ D g τ hD hB hDΛ => ?_⟩
  set L : ℕ := ⌊T⌋₊ with hL
  have hL1 : 1 ≤ L := Nat.le_floor (by exact_mod_cast hT)
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hLT : (L : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hTL : T < L + 1 := Nat.lt_floor_add_one T
  have hdist : ∀ b ∈ euclidBall w (T + 1), ∀ d ∈ D, ρ / 4 * L ≤ dist b d := by
    intro b hb d hd
    have h1 := mem_euclidBall.mp hb
    have h2 := (mem_euclidShell.mp (hD hd)).1
    have h3 := siteNorm_triangle d b w
    have h4 := siteNorm_le_dist d b
    rw [dist_comm] at h4
    have h5 : ρ * L ≤ ρ * T := mul_le_mul_of_nonneg_left hLT hρ.le
    have h6 : (1 + ρ) * T = T + ρ * T := by ring
    linarith
  refine (hC Λ _ D g τ hB hDΛ ?_ L hL1 (fun b hb b' hb' => ?_) hdist).trans (le_max_left _ _)
  · refine Finset.disjoint_left.mpr fun b hb hd => ?_
    have h1 := hdist b hb b hd
    rw [dist_self] at h1
    have h2 : 0 < ρ / 4 * L := by positivity
    linarith
  · have h1 := (dist_le_siteNorm b w).trans (mem_euclidBall.mp hb).le
    have h2 := (dist_le_siteNorm b' w).trans (mem_euclidBall.mp hb').le
    have h3 := dist_triangle_right b b' w
    linarith

/-! ### The two shells -/

section State

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- **The inner shell**, with the roles exchanged. -/
theorem stateRange_le_inner (h : ℝ) {w : Site} {a : ℕ} {s N δ : ℝ} (ha : 1 ≤ a)
    (has : 2 * (a : ℝ) < s) (hδ : 0 ≤ δ)
    (hdecay : ∀ z : Site, s ≤ siteNorm z → ∀ e : Bool,
      stateRange β (constField h) (closedCube z a) (signedAgree (closedCube 0 a) e)
        ≤ δ * stateExpect β (constField h) (agreeOn (closedCube 0 a : Finset Site) fun _ => e))
    (hN : ((setKeys a (euclidShell w s)).card : ℝ) ≤ N) {F : (Site → Bool) → ℝ} (hF : Continuous F)
    (hmono : Monotone F) (hdep : DependsOn F {x : Site | s ≤ siteNorm (x - w)}) :
    stateRange β (constField h) (closedCube w a) F
      ≤ N * (2 * δ) * stateRange β (constField h) (euclidBall w (s + 1)) F := by
  have hE := stateRange_nonneg hβ hplus (constField h) (euclidBall w (s + 1)) hF hmono
  have hreveal := stateRange_le_exchange hβ hplus (constField h) (B := closedCube w a)
    (S := euclidShell w s) (E := euclidBall w (s + 1)) (I := {u : Site | siteNorm (u - w) < s})
    (fun y hy => by
      have h1 := mem_closedCube.mp (mem_coe.mp hy)
      have h2 := siteNorm_le_dist y w
      show siteNorm (y - w) < s
      linarith)
    (fun y hy => mem_euclidBall.mpr (mem_euclidShell.mp hy).2)
    (fun u hu v huv => euclidShell_separates hu huv)
    (setKeys a (euclidShell w s)) (setPatch a (euclidShell w s))
    (fun k _ => setPatch_subset a _ k) (fun y hy => exists_mem_setPatch a hy) hF hmono
    (dependsOn_mono_set (fun y hy hy' => by
      have h1 : s ≤ siteNorm (y - w) := hy
      have h2 : siteNorm (y - w) < s := hy'
      linarith) hdep)
  have hone : ∀ k ∈ setKeys a (euclidShell w s), ∀ e : Bool,
      stateRange β (constField h) (setPatch a (euclidShell w s) k) (signedAgree (closedCube w a) e)
        / stateExpect β (constField h) (agreeOn (closedCube w a : Finset Site) fun _ => e) ≤ δ := by
    intro k hk e
    rw [div_le_iff₀ (stateExpect_const_pos hβ hplus _ _ e)]
    refine (stateRange_mono hβ hplus _ (setPatch_subset_closedCube ha hk)
      (continuous_signedAgree _ e) (signedAgree_mono _ e)).trans ?_
    obtain ⟨h1, h2⟩ := stateRange_signedAgree_translate hβ hplus h w
      (setCentre a (euclidShell w s) k) a e
    rw [h1, h2]
    exact hdecay _ (mem_euclidShell.mp (setCentre_mem hk)).1 e
  refine hreveal.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hE
  refine (Finset.sum_le_sum fun k hk => add_le_add (hone k hk true) (hone k hk false)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← two_mul]
  exact mul_le_mul_of_nonneg_right hN (by positivity)

/-- **The outer shell**, with bounded odds. -/
theorem stateRange_le_outer (g : Site → ℝ) {w : Site} {a : ℕ} {s s' N c Y : ℝ} (ha : 1 ≤ a)
    (hs : s ≤ s') (hc : 0 ≤ c) (hodds : OddsBound β (euclidBall w s) (euclidShell w s') c)
    (hN : ((setKeys a (euclidShell w s')).card : ℝ) ≤ N) {F : (Site → Bool) → ℝ}
    (hF : Continuous F) (hmono : Monotone F) (hdep : DependsOn F {x : Site | s' ≤ siteNorm (x - w)})
    (hY0 : 0 ≤ Y) (hY : ∀ z ∈ euclidShell w s', stateRange β g (closedCube z a) F ≤ Y) :
    stateRange β g (euclidBall w s) F
      ≤ N * (2 * (Real.exp c * (Real.exp c - 1))) * Y := by
  have hexp : 0 ≤ Real.exp c * (Real.exp c - 1) :=
    mul_nonneg (Real.exp_pos c).le (by linarith [Real.add_one_le_exp c])
  have hreveal := stateRange_le_reveal hβ hplus g (B := euclidBall w s) (S := euclidShell w s')
    (I := {u : Site | siteNorm (u - w) < s'})
    (fun y hy => lt_of_lt_of_le (mem_euclidBall.mp (mem_coe.mp hy)) hs)
    (fun y hy hy' => by
      have h1 := (mem_euclidShell.mp hy).1
      have h2 : siteNorm (y - w) < s' := hy'
      linarith)
    (fun u hu v huv => euclidShell_separates hu huv)
    (setKeys a (euclidShell w s')) (setPatch a (euclidShell w s'))
    (fun k _ => setPatch_subset a _ k) (fun y hy => exists_mem_setPatch a hy)
    (b := fun _ => c) (c := c) (fun _ _ => hc)
    (fun k _ Λ D g' τ hD => hodds Λ D g' τ (hD.trans (setPatch_subset a _ k))) hodds hF hmono
    (dependsOn_mono_set (fun y hy hy' => by
      have h1 : s' ≤ siteNorm (y - w) := hy
      have h2 : siteNorm (y - w) < s' := hy'
      linarith) hdep)
  refine hreveal.trans ?_
  refine (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    ((stateRange_mono hβ hplus g (setPatch_subset_closedCube ha hk) hF hmono).trans
      (hY _ (setCentre_mem hk))) (by positivity)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc N]
  exact mul_le_mul_of_nonneg_right hN (by positivity)

/-- The pair covariance against the range of the far spin on a block at the origin. -/
theorem abs_pairCov_le_range (h : ℝ) (x : Site) (a : ℕ) :
    |pairCov β h x| ≤ stateRange β (constField h) (closedCube 0 a) fun σ => spin (σ x) := by
  have hc0 := continuous_spin_apply (0 : Site)
  have hcx := continuous_spin_apply x
  have hD := stateRange_nonneg hβ hplus (constField h) (closedCube 0 a) hcx (spin_monotone x)
  have hsymm : pairCov β h x
      = covar β (constField h) (fun σ => spin (σ x)) fun σ => spin (σ 0) := by
    rw [pairCov, covar_eq β _ hc0 hcx, covar_eq β _ hcx hc0, mul_comm]
    congr 2
    funext σ
    ring
  have hvar : covar β (constField h) (fun σ => spin (σ 0)) (fun σ => spin (σ 0)) ≤ 1 := by
    rw [covar_eq β _ hc0 hc0]
    have h1 : (fun σ : Site → Bool => spin (σ 0) * spin (σ 0)) = fun _ => 1 := by
      funext σ
      cases σ 0 <;> norm_num [spin]
    have h2 : stateExpect β (constField h) (fun _ => (1 : ℝ)) = 1 := by simp [stateExpect]
    rw [h1, h2]
    nlinarith [mul_self_nonneg (stateExpect β (constField h) fun σ => spin (σ 0))]
  have hcov := abs_covar_le_range_mul hβ hplus (constField h) (closedCube 0 a) hcx (spin_monotone x)
    (Z := fun σ => spin (σ 0)) (dependsOn_mono_set (fun y hy => by
      rw [Set.mem_singleton_iff.mp hy]
      exact mem_coe.mpr (mem_closedCube.mpr (by rw [dist_self]; exact Nat.cast_nonneg a)))
      (dependsOn_spin 0))
  rw [hsymm]
  refine hcov.trans ?_
  have hsqrt : √(covar β (constField h) (fun σ => spin (σ 0)) fun σ => spin (σ 0)) ≤ 1 :=
    Real.sqrt_le_one.mpr hvar
  exact (mul_le_mul_of_nonneg_left hsqrt hD).trans (mul_one _).le

end State

/-! ### Iteration -/

/-- A quantity `f w ≤ 2` that contracts by the factor `q` in steps of length `D`, as long as the
distance from `x` is at least `ℓ`. -/
theorem iterate_contraction {f : Site → ℝ} {x : Site} {q ℓ D : ℝ} (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hf : ∀ w, f w ≤ 2)
    (hstep : ∀ w, ℓ ≤ siteNorm (x - w) → ∀ Y, 0 ≤ Y → (∀ z, siteNorm (z - w) ≤ D → f z ≤ Y) →
      f w ≤ q * Y) (k : ℕ) :
    ∀ w, ℓ + k * D ≤ siteNorm (x - w) → f w ≤ q ^ k * 2 := by
  induction k with
  | zero => intro w _; simpa using hf w
  | succ k ih =>
    intro w hw
    push_cast at hw
    have hkD : 0 ≤ (k : ℝ) * D := mul_nonneg (Nat.cast_nonneg k) hD
    have h1 := hstep w (by nlinarith) (q ^ k * 2) (by positivity) fun z hz => ih z (by
      have h2 := siteNorm_triangle x z w
      nlinarith)
    exact h1.trans (le_of_eq (by rw [pow_succ]; ring))

/-- For large `r` the polynomial number of patches loses against the exponential decay. -/
theorem exists_large_radius {A κ : ℝ} (hκ : 0 < κ) (r₀ : ℝ) :
    ∃ r : ℝ, r₀ < r ∧ A * r ^ 6 * Real.exp (-(κ * r)) ≤ 1 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 6 κ hκ).const_mul A
  rw [mul_zero] at h
  obtain ⟨r, h1, h2⟩ := ((h.eventually_lt_const one_pos).and (eventually_gt_atTop r₀)).exists
  refine ⟨r, h2, le_trans (le_of_eq ?_) h1.le⟩
  have h3 : r ^ (6 : ℝ) = r ^ 6 := by norm_cast
  rw [h3, neg_mul, mul_assoc]

/-- **Propagation over two shells.**  The decay (6.3) of the normalized indicators of one block at the
rate `m` gives exponential decay of the pair covariance at every rate below `m`. -/
theorem rate_below {Δ : ℝ} (hin : CriticalInputs Δ) {t : ℝ} (_ht : 0 < t) {m lam : ℝ} (_hm : 0 < m)
    (hlam : 0 < lam) (hpinned : PinnedDecay t m lam) {ν : ℝ} (hν0 : 0 < ν) (hν : ν < m) :
    RateBelow t ν := by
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
    (κ := m - ν * (1 + 2 * ρ)) (by linarith) (max 1 (2 * lam))
  have hr1 : 1 < r := (le_max_left _ _).trans_lt hr
  have hrlam : 2 * lam < r := (le_max_right _ _).trans_lt hr
  have hr0 : 0 < r := by linarith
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
  set h : ℝ := t / criticalScale R with hh
  -- one step of the contraction
  have hstep : ∀ (F : (Site → Bool) → ℝ), Continuous F → Monotone F → ∀ w : Site,
      DependsOn F {x : Site | 2 * T ≤ siteNorm (x - w)} → ∀ Y, 0 ≤ Y →
      (∀ z, siteNorm (z - w) ≤ (1 + 2 * ρ) * T →
        stateRange criticalCoupling (constField h) (closedCube z a) F ≤ Y) →
      stateRange criticalCoupling (constField h) (closedCube w a) F ≤ q * Y := by
    intro F hF hmono w hdep Y hY0 hY
    have h1 := stateRange_le_inner hβ hplus h (w := w) (N := N)
      (δ := C * Real.exp (-(m * r))) ha1 haT (by positivity) hRdecay
      (card_shellPatches_le hlam hr0 ha1 haR' (by linarith) (by linarith)) hF hmono
      (dependsOn_mono_set (fun y hy => by
        have h2 : 2 * T ≤ siteNorm (y - w) := hy
        show T ≤ siteNorm (y - w)
        linarith) hdep)
    have h2 := stateRange_le_outer hβ hplus (constField h) (w := w) (s := T + 1)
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
  refine ⟨2 * Real.exp (ν * (3 + 2 * ρ) * r), fun x => ?_⟩
  set f : Site → ℝ := fun w =>
    stateRange criticalCoupling (constField h) (closedCube w a) fun σ => spin (σ x) with hf
  have hf2 : ∀ w, f w ≤ 2 := fun w => stateRange_le_two hβ hplus _ _ (continuous_spin_apply x)
    fun σ => by cases σ x <;> norm_num [spin]
  set D : ℝ := (1 + 2 * ρ) * T with hD
  have hD0 : 0 < D := by positivity
  have hiter := iterate_contraction (f := f) (x := x) (q := q) (ℓ := 2 * T) (D := D)
    (Real.exp_pos _).le hD0.le hf2 fun w hw Y hY0 hY =>
      hstep _ (continuous_spin_apply x) (spin_monotone x) w
        (dependsOn_mono_set (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hw)
          (dependsOn_spin x)) Y hY0 hY
  -- the number of steps
  set k : ℕ := ⌊(siteNorm x - 2 * T) / D⌋₊ with hk
  have hk1 : siteNorm x - 2 * T < (k + 1) * D := by
    rw [← div_lt_iff₀ hD0]; exact Nat.lt_floor_add_one _
  have hfk : f 0 ≤ q ^ k * 2 := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, pow_zero, one_mul]; exact hf2 0
    · refine hiter k 0 ?_
      have h1 : 0 ≤ (siteNorm x - 2 * T) / D := by
        by_contra hneg
        rw [hk, Nat.floor_of_nonpos (not_le.mp hneg).le] at h0
        exact lt_irrefl _ h0
      have h2 := Nat.floor_le h1
      rw [← hk, le_div_iff₀ hD0] at h2
      rw [sub_zero]
      linarith
  have hqk : q ^ k ≤ Real.exp (ν * (3 + 2 * ρ) * r) * Real.exp (-(ν * siteNorm x / R)) := by
    rw [hq, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : siteNorm x / R ≤ 2 * r + (k + 1) * ((1 + 2 * ρ) * r) := by
      rw [div_le_iff₀ hR0]
      calc siteNorm x ≤ 2 * T + (k + 1) * D := by linarith
        _ = (2 * r + (k + 1) * ((1 + 2 * ρ) * r)) * R := by rw [hD, hT]; ring
    have h2 := mul_le_mul_of_nonneg_left h1 hν0.le
    rw [mul_div_assoc]
    linarith
  rw [stateCov_eq]
  calc |pairCov criticalCoupling h x| ≤ f 0 := abs_pairCov_le_range hβ hplus h x a
    _ ≤ q ^ k * 2 := hfk
    _ ≤ Real.exp (ν * (3 + 2 * ρ) * r) * Real.exp (-(ν * siteNorm x / R)) * 2 :=
        mul_le_mul_of_nonneg_right hqk two_pos.le
    _ = 2 * Real.exp (ν * (3 + 2 * ρ) * r) * Real.exp (-(ν * siteNorm x / R)) := by ring

end IsingMag

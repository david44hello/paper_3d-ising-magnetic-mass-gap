-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.BlockSteps
public import IsingMag.Lattice.SmearCovariance

/-!
# Ranges between two blocks

Tools for the step from block covariances to constant assignments of blocks (Section 6.2).

* `stateRange_cube_le_general`: (3.7) for a cube of radius `n L` and cells of side `L`.
* `stateRange_eq_covar`: the range as a sum of two covariances.
* `exists_block_odds`, `exists_block_bounds`: ranges between two separated blocks are bounded.
* `field_scale_le_ratio`: the field is weak below the magnetic scale.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β ε K : ℝ}

/-- The odds of two blocks of radius `a` whose centres have distance at least `3 a`. -/
theorem exists_block_odds (hodds : ConditionalOdds β (avg β)) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (y z : Site) (a : ℕ), 1 ≤ a → 3 * (a : ℝ) ≤ dist y z →
      OddsBound β (closedCube y a) (closedCube z a) c := by
  obtain ⟨C, hC⟩ := hodds.bounded_ratio 1 2 one_pos two_pos
  refine ⟨max C 0, le_max_right _ _, fun y z a ha hyz Λ D' g τ hD' hB hD => ?_⟩
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hfar : ∀ b ∈ closedCube y a, ∀ d ∈ D', (a : ℝ) ≤ dist b d := fun b hb d hd => by
    have h1 := mem_closedCube.mp hb
    have h2 := mem_closedCube.mp (hD' hd)
    have h3 := dist_triangle4 y b d z
    rw [dist_comm y b] at h3
    linarith
  refine (hC Λ (closedCube y a) D' g τ hB hD (Finset.disjoint_left.mpr fun x hx hx' => ?_) a ha
    (fun b hb b' hb' => ?_) fun b hb d hd => by rw [one_mul]; exact hfar b hb d hd).trans
    (le_max_left _ _)
  · have := hfar x hx x hx'
    rw [dist_self] at this
    linarith
  · have h1 := mem_closedCube.mp hb
    have h2 := mem_closedCube.mp hb'
    have h3 := dist_triangle_right b b' y
    linarith

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (hA : AvgBounds β ε K)

include hβ hplus

/-- (3.7) for a cube of radius `n L`. -/
theorem stateRange_cube_le_general {c : ℝ} (hc : 0 ≤ c) (hfar : FarOdds β c) (g : Site → ℝ)
    (x : Site) {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) {F : (Site → Bool) → ℝ} (hF : IsLocal F)
    (hmono : Monotone F)
    (hdep : DependsOn F ((closedCube x (4 * (n * L)) : Finset Site) : Set Site)ᶜ) {Y : ℝ}
    (hY : ∀ z, dist z x = ((3 * (n * L) : ℕ) : ℝ) → stateRange β g (closedCube z L) F ≤ Y)
    (hY0 : 0 ≤ Y) :
    stateRange β g (closedCube x (n * L)) F
      ≤ (12 * n) ^ 3 * (2 * (Real.exp c * (Real.exp c - 1))) * Y := by
  have hnL : 1 ≤ n * L := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hnL0 : (0 : ℝ) < ((n * L : ℕ) : ℝ) := by exact_mod_cast hnL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hodds : ∀ S ⊆ shell x (3 * (n * L)), OddsBound β (closedCube x (n * L)) S c := fun S hS =>
    hfar x (n * L) _ S hnL Subset.rfl fun y hy => by
      rw [mem_shell.mp (hS hy), Nat.cast_mul 3 (n * L)]; norm_num
  have hexp : 0 ≤ Real.exp c * (Real.exp c - 1) :=
    mul_nonneg (Real.exp_pos c).le (by linarith [Real.add_one_le_exp c])
  refine (stateRange_le_reveal hβ hplus g (B := closedCube x (n * L)) (S := shell x (3 * (n * L)))
    (I := {u : Site | dist u x < ((3 * (n * L) : ℕ) : ℝ)})
    (fun y hy => by
      have := mem_closedCube.mp hy
      show dist y x < ((3 * (n * L) : ℕ) : ℝ)
      rw [Nat.cast_mul 3 (n * L), Nat.cast_ofNat]
      linarith)
    (fun y hy => inside_not_mem_shell hy) (fun u hu w huw => shell_separates hu huw)
    (shellKeys x L (3 * (n * L))) (patch x L (3 * (n * L)))
    (fun k _ => patch_subset_shell x L _ k)
    (fun y hy => exists_mem_patch L hy) (b := fun _ => c) (c := c) (fun _ _ => hc)
    (fun k _ => hodds _ (patch_subset_shell x L _ k)) (hodds _ Subset.rfl)
    hF.continuous hmono (dependsOn_mono_set (fun y hy => ?_) hdep)).trans ?_
  · intro hy'
    refine hy (mem_coe.mpr (mem_closedCube.mpr ?_))
    have : dist y x < ((3 * (n * L) : ℕ) : ℝ) := hy'
    rw [Nat.cast_mul 3 (n * L), Nat.cast_ofNat] at this
    rw [Nat.cast_mul 4 (n * L), Nat.cast_ofNat]
    linarith
  · have hterm : ∀ k ∈ shellKeys x L (3 * (n * L)),
        2 * (Real.exp c * (Real.exp c - 1)) * stateRange β g (patch x L (3 * (n * L)) k) F
          ≤ 2 * (Real.exp c * (Real.exp c - 1)) * Y := fun k hk =>
      mul_le_mul_of_nonneg_left ((stateRange_mono hβ hplus g (patch_subset_closedCube hL hk)
        hF.continuous hmono).trans (hY _ (dist_patchCentre hk))) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard := card_shellKeys_le (x := x) (d := L) (v := 3 * (n * L)) hL
      ((Nat.le_mul_of_pos_left L (by omega)).trans (Nat.le_mul_of_pos_left _ (by norm_num)))
    have h12 : (4 * ((3 * (n * L) : ℕ) : ℝ) / L) ^ 3 = (12 * n) ^ 3 := by
      push_cast
      congr 1
      field_simp
      ring
    rw [h12] at hcard
    rw [mul_assoc ((12 * (n : ℝ)) ^ 3)]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem continuous_agreeOn (V : Finset Site) (e : Bool) :
    Continuous (agreeOn (V : Set Site) fun _ => e) := by
  have : (agreeOn (V : Set Site) fun _ => e)
      = fun σ => (if e then 1 else -1) * signedAgree V e σ := by
    funext σ; cases e <;> simp [signedAgree]
  rw [this]
  exact continuous_const.mul (isLocal_of_dependsOn (dependsOn_signedAgree V e)).continuous

theorem stateExpect_agreeOn_pos' (g : Site → ℝ) (V : Finset Site) (e : Bool) :
    0 < stateExpect β g (agreeOn V fun _ => e) :=
  stateExpect_agreeOn_pos (β := β) hβ hplus g
    (l := atTop) (Λ := fun n : ℕ => cube n) (G := fun _ => g)
    (fun m => eventually_cube_subset m) (fun _ => Eventually.of_forall fun _ _ _ => rfl) V e

theorem stateRange_eq_expect (g : Site → ℝ) (V : Finset Site) (F : (Site → Bool) → ℝ) :
    stateRange β g V F
      = stateExpect β g (fun σ => agreeOn V (fun _ => true) σ * F σ)
          / stateExpect β g (agreeOn V fun _ => true)
        - stateExpect β g (fun σ => agreeOn V (fun _ => false) σ * F σ)
          / stateExpect β g (agreeOn V fun _ => false) := by
  rw [stateRange, pinnedRange, setIntegral_agree, setIntegral_agree]; rfl

theorem covar_signedAgree (g : Site → ℝ) (V : Finset Site) (e : Bool) {F : (Site → Bool) → ℝ}
    (hF : Continuous F) :
    covar β g (signedAgree V e) F = (if e then 1 else -1)
      * (stateExpect β g (fun σ => agreeOn V (fun _ => e) σ * F σ)
        - stateExpect β g (agreeOn V fun _ => e) * stateExpect β g F) := by
  have hs : Continuous (signedAgree V e) :=
    (isLocal_of_dependsOn (dependsOn_signedAgree V e)).continuous
  rw [covar_eq β g hs hF]
  have e1 : stateExpect β g (fun σ => signedAgree V e σ * F σ)
      = (if e then 1 else -1) * stateExpect β g (fun σ => agreeOn V (fun _ => e) σ * F σ) := by
    rw [stateExpect, stateExpect, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun σ => by simp only [signedAgree]; ring)
  have e2 : stateExpect β g (signedAgree V e)
      = (if e then 1 else -1) * stateExpect β g (agreeOn V fun _ => e) := by
    rw [stateExpect, stateExpect, ← integral_const_mul]
    rfl
  rw [e1, e2]
  ring

/-- The range as a sum of two covariances. -/
theorem stateRange_eq_covar (g : Site → ℝ) (V : Finset Site) {F : (Site → Bool) → ℝ}
    (hF : Continuous F) :
    stateRange β g V F
      = covar β g (signedAgree V true) F / stateExpect β g (agreeOn V fun _ => true)
        + covar β g (signedAgree V false) F / stateExpect β g (agreeOn V fun _ => false) := by
  have hT := (stateExpect_agreeOn_pos' hβ hplus g V true).ne'
  have hFp := (stateExpect_agreeOn_pos' hβ hplus g V false).ne'
  rw [stateRange_eq_expect hβ hplus, covar_signedAgree hβ hplus g V true hF,
    covar_signedAgree hβ hplus g V false hF]
  simp only [if_true, Bool.false_eq_true, if_false]
  field_simp
  ring

/-- The covariance of a constant assignment with an increasing function. -/
theorem covar_signedAgree_le (g : Site → ℝ) (V : Finset Site) (e : Bool) {F : (Site → Bool) → ℝ}
    (hF : Continuous F) (hmono : Monotone F) :
    covar β g (signedAgree V e) F
      ≤ stateRange β g V F * stateExpect β g (agreeOn V fun _ => e) := by
  refine (le_abs_self _).trans ?_
  have h1 : |(if e then (1 : ℝ) else -1)| = 1 := by cases e <;> simp
  rw [covar_signedAgree hβ hplus g V e hF, abs_mul, h1, one_mul]
  exact abs_mean_agree_sub_le hβ hplus g V e hF hmono

/-- The variance of a nonnegative combination of spins is at most its zero-field value. -/
theorem covar_linearSum_self_le (g : Site → ℝ) (Q : Finset Site) {d : Site → ℝ}
    (hd : ∀ x ∈ Q, 0 ≤ d x) : covar β g (linearSum Q d) (linearSum Q d) ≤ quadForm β Q d :=
  le_of_tendsto' (tendsto_boxCov_cube hβ hplus g
    (isLocal_of_dependsOn (dependsOn_linearSum Q d)).continuous
    (isLocal_of_dependsOn (dependsOn_linearSum Q d)).continuous) fun n =>
      boxCov_linearSum_le hβ (cube n) g Q hd

include hA

/-- Ranges between two separated blocks are bounded. -/
theorem exists_block_bounds (hodds : ConditionalOdds β (avg β)) : ∃ B : ℝ, 0 < B ∧
    ∀ (g : Site → ℝ) (y z : Site) (a : ℕ), 1 ≤ a → 3 * (a : ℝ) ≤ dist y z →
      (∀ e : Bool, stateRange β g (closedCube z a) (signedAgree (closedCube y a) e)
        ≤ B * stateExpect β g (agreeOn (closedCube y a : Finset Site) fun _ => e)) ∧
      stateRange β g (closedCube z a) (blockSpin (closedCube y a) (avg β a)) ≤ B := by
  obtain ⟨c, hc, hblock⟩ := exists_block_odds hodds
  have hK := hA.K_pos hβ
  have hK1 := hA.one_le
  set B₁ : ℝ := 2 * (Real.exp c * (Real.exp c - 1)) with hB₁
  have hB₁0 : 0 ≤ B₁ := by
    have : 0 ≤ Real.exp c - 1 := by linarith [Real.add_one_le_exp c]
    positivity
  refine ⟨B₁ * (4 * K) + B₁ + 1, by positivity, fun g y z a ha hyz => ?_⟩
  have hdisj : ∀ y z : Site, 3 * (a : ℝ) ≤ dist y z → Disjoint (closedCube y a) (closedCube z a) := by
    intro y z hyz
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    have h1 := mem_closedCube.mp hx
    have h2 := mem_closedCube.mp hx'
    have h3 := dist_triangle_left y z x
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    linarith
  have hV : ∀ (y z : Site), 3 * (a : ℝ) ≤ dist y z → ∀ e : Bool,
      stateRange β g (closedCube z a) (signedAgree (closedCube y a) e)
        ≤ B₁ * stateExpect β g (agreeOn (closedCube y a : Finset Site) fun _ => e) :=
    fun y z hyz e => stateRange_signedAgree_le hβ hplus g (hdisj y z hyz) (hblock y z a ha hyz) e
  refine ⟨fun e => (hV y z hyz e).trans (mul_le_mul_of_nonneg_right ?_
    (stateExpect_agreeOn_pos' hβ hplus g _ e).le), ?_⟩
  · have : 0 ≤ B₁ * (4 * K) := by positivity
    linarith
  · have hd0 : ∀ x ∈ closedCube y a, (0 : ℝ) ≤ ((closedCube y a).card * √(avg β a))⁻¹ :=
      fun x _ => by positivity
    have hvar : covar β g (blockSpin (closedCube y a) (avg β a)) (blockSpin (closedCube y a) (avg β a))
        ≤ 4 * K := by
      rw [hA.blockSpin_eq hβ β]
      exact (covar_linearSum_self_le hβ hplus g _ hd0).trans (hA.quadForm_blockSpin_le hβ y ha)
    have hsqrt : √(covar β g (blockSpin (closedCube y a) (avg β a))
        (blockSpin (closedCube y a) (avg β a))) ≤ 2 * K := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, hvar.trans ?_⟩
      nlinarith
    have hblockdep : DependsOn (blockSpin (closedCube y a) (avg β a)) (closedCube y a : Set Site) := by
      rw [hA.blockSpin_eq hβ β]; exact dependsOn_linearSum _ _
    have hcont := (isLocal_of_dependsOn hblockdep).continuous
    have hzy : 3 * (a : ℝ) ≤ dist z y := by rw [dist_comm]; exact hyz
    have hterm : ∀ e : Bool, covar β g (signedAgree (closedCube z a) e)
        (blockSpin (closedCube y a) (avg β a))
          / stateExpect β g (agreeOn (closedCube z a : Finset Site) fun _ => e) ≤ B₁ * (2 * K) := by
      intro e
      have hP := stateExpect_agreeOn_pos' hβ hplus g (closedCube z a) e
      rw [div_le_iff₀ hP]
      have h1 := abs_covar_le_range_mul hβ hplus g (closedCube y a)
        (isLocal_of_dependsOn (dependsOn_signedAgree (closedCube z a) e)).continuous
        (signedAgree_mono _ e) hblockdep
      refine (le_abs_self _).trans (h1.trans ?_)
      calc _ ≤ B₁ * stateExpect β g (agreeOn (closedCube z a : Finset Site) fun _ => e) * (2 * K) :=
            mul_le_mul (hV z y hzy e) hsqrt (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by ring
    rw [stateRange_eq_covar hβ hplus g _ hcont]
    have h2 := hterm true
    have h3 := hterm false
    linarith

omit hplus in
/-- The field is weak at all scales below the magnetic scale. -/
theorem field_scale_le_ratio {h Θ : ℝ} {N r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hw : WeakField β h N Θ) : h ^ 2 * ((r : ℝ) ^ 6 * avg β r) ≤ K * Θ * (r / N) := by
  have hK := hA.K_pos hβ
  have hN : 1 ≤ N := hr1.trans hrN
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hrN' : (r : ℝ) ≤ N := by exact_mod_cast hrN
  have hAN := avg_pos hβ hN
  have hg := hA.growth r N hr1 hrN
  have hq1 : 1 ≤ (N : ℝ) / r := by rw [le_div_iff₀ hr0, one_mul]; exact hrN'
  have hg2 : ((N : ℝ) / r) ^ (3 / 2 : ℝ) ≤ ((N : ℝ) / r) ^ 2 := by
    calc _ ≤ ((N : ℝ) / r) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
      _ = _ := by norm_cast
  have h1 : (r : ℝ) ^ 6 * avg β r ≤ K * (r / N) * ((N : ℝ) ^ 6 * avg β N) := by
    calc (r : ℝ) ^ 6 * avg β r ≤ (r : ℝ) ^ 6 * (K * ((N : ℝ) / r) ^ 2 * avg β N) := by
          refine mul_le_mul_of_nonneg_left (hg.trans ?_) (by positivity)
          gcongr
      _ = K * (r / N) * ((r : ℝ) ^ 3 * (N : ℝ) ^ 3 * avg β N) := by field_simp
      _ ≤ K * (r / N) * ((N : ℝ) ^ 3 * (N : ℝ) ^ 3 * avg β N) := by gcongr
      _ = _ := by ring
  calc h ^ 2 * ((r : ℝ) ^ 6 * avg β r)
      ≤ h ^ 2 * (K * (r / N) * ((N : ℝ) ^ 6 * avg β N)) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg h)
    _ = K * (r / N) * (h ^ 2 * ((N : ℝ) ^ 6 * avg β N)) := by ring
    _ ≤ K * (r / N) * Θ := mul_le_mul_of_nonneg_left hw.small (by positivity)
    _ = _ := by ring

end State

end IsingMag

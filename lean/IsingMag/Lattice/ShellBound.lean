-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Response
public import IsingMag.Lattice.Odds
public import IsingMag.Lattice.Patches

/-!
# A shell of patches in a constant field

* `stateRange_le_shell`: (3.4), the range on a set inside a shell is bounded by the sum of the ranges
  on the patches of the shell.
* `stateRange_iterate`: Lemma 3.1, iterated over the scales `d, H d, …, H ^ j d`.
* `covar_sum_spins_le`: (3.5).
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β ε K : ℝ}

/-- The first bound of `exists_odds_bounds`. -/
def ShellOdds (β K₀ C : ℝ) : Prop :=
  ∀ (x z : Site) (a L v d : ℕ) (B T : Finset Site), 1 ≤ a → a ≤ L → 1 ≤ d → K₀ * d < L →
    3 * L ≤ v → v ≤ 4 * L → B ⊆ closedCube x a → dist z x = v → T ⊆ closedCube z d →
    OddsBound β B T (C * (avg β L / √(avg β a * avg β d)))

/-- The second bound of `exists_odds_bounds`. -/
def FarOdds (β c : ℝ) : Prop :=
  ∀ (x : Site) (L : ℕ) (B S : Finset Site), 1 ≤ L → B ⊆ closedCube x L →
    (∀ y ∈ S, 3 * (L : ℝ) ≤ dist y x) → OddsBound β B S c

theorem inside_not_mem_shell {x y : Site} {v : ℕ} (hy : y ∈ shell x v) :
    y ∉ {u : Site | dist u x < v} := by
  rw [mem_shell] at hy
  simp [hy]

theorem dependsOn_mono_set {F : (Site → Bool) → ℝ} {S T : Set Site} (hST : S ⊆ T)
    (hF : DependsOn F S) : DependsOn F T := fun _ _ h => hF fun x hx => h x (hST hx)

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (hA : AvgBounds β ε K)

include hβ hplus hA

/-- (3.4): the range on a set of radius `a ≤ L` against the ranges on the patches of a shell of
radius between `3 L` and `4 L`. -/
theorem stateRange_le_shell {K₀ C c : ℝ} (hC : 0 < C) (hshell : ShellOdds β K₀ C)
    (hfar : FarOdds β c) (h : ℝ) {x : Site} {a L d v : ℕ} (ha : 1 ≤ a) (haL : a ≤ L) (hd : 1 ≤ d)
    (hdL : K₀ * d < L) (hdL' : d ≤ L) (h3 : 3 * L ≤ v) (h4 : v ≤ 4 * L) {B : Finset Site}
    (hB : B ⊆ closedCube x a) {F : (Site → Bool) → ℝ} (hF : IsLocal F) (hmono : Monotone F)
    (hdep : DependsOn F ((closedCube x (8 * L) : Finset Site) : Set Site)ᶜ) :
    stateRange β (constField h) B F
      ≤ 2 * Real.exp c * Real.exp (C * K) * C * (avg β L / √(avg β a * avg β d))
        * ∑ k ∈ shellKeys x d v, stateRange β (constField h) (patch x d v k) F := by
  have hL : 1 ≤ L := ha.trans haL
  have hAa := avg_pos hβ ha
  have hAd := avg_pos hβ hd
  have hAL := avg_pos hβ hL
  have hK := hA.K_pos hβ
  set b : ℝ := C * (avg β L / √(avg β a * avg β d)) with hb
  have hb0 : 0 ≤ b := by positivity
  have hbK : b ≤ C * K := by
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hAa hAd))]
    have h1 := hA.avg_le hβ ha haL
    have h2 := hA.avg_le hβ hd hdL'
    have h5 : avg β L / K ≤ √(avg β a * avg β d) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc avg β L ^ 2 = avg β L * avg β L := sq _
        _ ≤ K * avg β a * (K * avg β d) := mul_le_mul h1 h2 hAL.le (by positivity)
        _ = avg β a * avg β d * K ^ 2 := by ring
    rw [div_le_iff₀ hK] at h5
    linarith
  have hexp : Real.exp b - 1 ≤ b * Real.exp (C * K) := by
    have h1 : Real.exp b - 1 ≤ b * Real.exp b := by
      have h2 := Real.add_one_le_exp (-b)
      have h3 : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos b]
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbK) hb0)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hv3 : 3 * (L : ℝ) ≤ v := by exact_mod_cast h3
  have hv4 : (v : ℝ) ≤ 4 * L := by exact_mod_cast h4
  have haL' : (a : ℝ) ≤ L := by exact_mod_cast haL
  have hreveal := stateRange_le_reveal hβ hplus (constField h) (B := B) (S := shell x v)
    (I := {u : Site | dist u x < v})
    (fun y hy => by
      have := mem_closedCube.mp (hB hy)
      show dist y x < v
      linarith)
    (fun y hy => inside_not_mem_shell hy) (fun u hu w huw => shell_separates hu huw)
    (shellKeys x d v) (patch x d v) (fun k _ => patch_subset_shell x d v k)
    (fun y hy => exists_mem_patch d hy) (b := fun _ => b) (c := c) (fun _ _ => hb0)
    (fun k hk => hshell x (patchCentre x d v k) a L v d B (patch x d v k) ha haL hd hdL h3 h4 hB
      (dist_patchCentre hk) (patch_subset_closedCube hd hk))
    (hfar x L B (shell x v) hL (hB.trans (closedCube_mono x haL)) fun y hy => by
      rw [mem_shell.mp hy]; exact hv3)
    hF.continuous hmono (dependsOn_mono_set (fun y hy => ?_) hdep)
  · refine hreveal.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_
      (stateRange_nonneg hβ hplus _ _ hF.continuous hmono)
    calc 2 * (Real.exp c * (Real.exp b - 1)) ≤ 2 * (Real.exp c * (b * Real.exp (C * K))) := by
          gcongr
      _ = _ := by rw [hb]; ring
  · intro hy'
    refine hy (mem_coe.mpr (mem_closedCube.mpr ?_))
    have : dist y x < v := hy'
    push_cast
    linarith

/-- (3.5): the covariance with the sum of the spins of a cube. -/
theorem covar_sum_spins_le {h : ℝ} (hh : 0 < h) (P : Finset Site) {F : (Site → Bool) → ℝ}
    (hF : IsLocal F) (hmono : Monotone F) :
    ∑ y ∈ P, covar β (constField h) F (fun σ => spin (σ y))
      ≤ stateRange β (constField h) P F * √(P.card * (magnetization β h / h)) := by
  have h1 := covar_linearSum_right hβ hplus (constField h) hF.continuous P fun _ => 1
  simp only [one_mul] at h1
  rw [← h1]
  refine (le_abs_self _).trans ((abs_covar_le_range_mul hβ hplus (constField h) P hF.continuous
    hmono (dependsOn_linearSum P _)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
      (stateRange_nonneg hβ hplus _ _ hF.continuous hmono)))
  exact covar_sum_self_le hβ hplus hh P

/-- Lemma 3.1, iterated `j` times. -/
theorem stateRange_iterate {H : ℕ} (hH : 2 ≤ H) {δ M κ h : ℝ} (hδ : 0 ≤ δ) (hh : 0 ≤ h)
    (hosc : ∀ (z : Site) (d : ℕ), 1 ≤ d → ∀ h : ℝ, 0 ≤ h →
      h ^ 2 * (((H * d : ℕ) : ℝ) ^ 6 * avg β (H * d)) ≤ κ →
      ∀ F : (Site → Bool) → ℝ, IsLocal F → Monotone F →
        DependsOn F ((closedCube z (H * d) : Finset Site) : Set Site)ᶜ →
        stateRange β (constField h) (closedCube z d) F
          ≤ δ * stateRange β (constField h) (closedCube z (H * d)) F
            + M * covar β (constField h) F (blockSpin (closedCube z d) (avg β d)))
    (z : Site) {d : ℕ} (hd : 1 ≤ d) {F : (Site → Bool) → ℝ} (hF : IsLocal F) (hmono : Monotone F)
    (j : ℕ) (hsmall : ∀ i < j, h ^ 2 * (((H ^ (i + 1) * d : ℕ) : ℝ) ^ 6
      * avg β (H ^ (i + 1) * d)) ≤ κ)
    (hdep : DependsOn F ((closedCube z (H ^ j * d) : Finset Site) : Set Site)ᶜ) :
    stateRange β (constField h) (closedCube z d) F
      ≤ δ ^ j * stateRange β (constField h) (closedCube z (H ^ j * d)) F
        + ∑ i ∈ range j, δ ^ i * (M * covar β (constField h) F
          (blockSpin (closedCube z (H ^ i * d)) (avg β (H ^ i * d)))) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsub : closedCube z (H ^ j * d) ⊆ closedCube z (H ^ (j + 1) * d) :=
      closedCube_mono z (Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by omega) j.le_succ))
    have h1 := ih (fun i hi => hsmall i (by omega))
      (dependsOn_mono_set (Set.compl_subset_compl.mpr (coe_subset.mpr hsub)) hdep)
    have hassoc : H * (H ^ j * d) = H ^ (j + 1) * d := by ring
    have h2 := hosc z (H ^ j * d) (Nat.one_le_iff_ne_zero.mpr (by positivity)) h hh
      (by rw [hassoc]; exact hsmall j (by omega)) F hF hmono (by rw [hassoc]; exact hdep)
    rw [hassoc] at h2
    rw [sum_range_succ]
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hδ j)
    calc _ ≤ _ := h1
      _ ≤ δ ^ j * (δ * stateRange β (constField h) (closedCube z (H ^ (j + 1) * d)) F
            + M * covar β (constField h) F (blockSpin (closedCube z (H ^ j * d))
              (avg β (H ^ j * d)))) + _ := add_le_add_left h3 _
      _ = _ := by rw [pow_succ]; ring

end State

end IsingMag

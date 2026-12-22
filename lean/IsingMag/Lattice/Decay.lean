-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.MagneticContraction

/-!
# Iteration of the contraction

* `stateRange_cube_le`: (3.7), the range on a cube of radius `8 L` against the ranges on cubes of
  radius `L` with centres at distance `24 L`.
* `stateRange_decay`: after `k` steps the range on a set is at most `2 ^ (-k)` times a bound for the
  ranges on cubes of radius `L` far from the support.
* `stateRange_signedAgree_le`: such a bound for the indicator of a constant assignment.
* `abs_mean_agree_sub_le`: the correlation of two constant assignments against a range.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β ε K : ℝ}

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (hA : AvgBounds β ε K)

include hβ hplus

/-- (3.7). -/
theorem stateRange_cube_le {c : ℝ} (hc : 0 ≤ c) (hfar : FarOdds β c) (g : Site → ℝ) (x : Site)
    {L : ℕ} (hL : 1 ≤ L) {F : (Site → Bool) → ℝ} (hF : IsLocal F) (hmono : Monotone F)
    (hdep : DependsOn F ((closedCube x (32 * L) : Finset Site) : Set Site)ᶜ) {Y : ℝ}
    (hY : ∀ z, dist z x = ((24 * L : ℕ) : ℝ) → stateRange β g (closedCube z L) F ≤ Y) (hY0 : 0 ≤ Y) :
    stateRange β g (closedCube x (8 * L)) F
      ≤ 96 ^ 3 * (2 * (Real.exp c * (Real.exp c - 1))) * Y := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hodds : ∀ S ⊆ shell x (24 * L), OddsBound β (closedCube x (8 * L)) S c := fun S hS =>
    hfar x (8 * L) _ S (by omega) Subset.rfl fun y hy => by
      rw [mem_shell.mp (hS hy)]; push_cast; linarith
  have hexp : 0 ≤ Real.exp c * (Real.exp c - 1) :=
    mul_nonneg (Real.exp_pos c).le (by linarith [Real.add_one_le_exp c])
  refine (stateRange_le_reveal hβ hplus g (B := closedCube x (8 * L)) (S := shell x (24 * L))
    (I := {u : Site | dist u x < ((24 * L : ℕ) : ℝ)})
    (fun y hy => by
      have := mem_closedCube.mp hy
      show dist y x < ((24 * L : ℕ) : ℝ)
      push_cast at this ⊢
      linarith)
    (fun y hy => inside_not_mem_shell hy) (fun u hu w huw => shell_separates hu huw)
    (shellKeys x L (24 * L)) (patch x L (24 * L)) (fun k _ => patch_subset_shell x L _ k)
    (fun y hy => exists_mem_patch L hy) (b := fun _ => c) (c := c) (fun _ _ => hc)
    (fun k _ => hodds _ (patch_subset_shell x L _ k)) (hodds _ Subset.rfl)
    hF.continuous hmono (dependsOn_mono_set (fun y hy => ?_) hdep)).trans ?_
  · intro hy'
    refine hy (mem_coe.mpr (mem_closedCube.mpr ?_))
    have : dist y x < ((24 * L : ℕ) : ℝ) := hy'
    push_cast at this ⊢
    linarith
  · have hterm : ∀ k ∈ shellKeys x L (24 * L),
        2 * (Real.exp c * (Real.exp c - 1)) * stateRange β g (patch x L (24 * L) k) F
          ≤ 2 * (Real.exp c * (Real.exp c - 1)) * Y := fun k hk =>
      mul_le_mul_of_nonneg_left ((stateRange_mono hβ hplus g (patch_subset_closedCube hL hk)
        hF.continuous hmono).trans (hY _ (dist_patchCentre hk))) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard := card_shellKeys_le (x := x) (d := L) (v := 24 * L) hL (by omega)
    have h96 : (4 * ((24 * L : ℕ) : ℝ) / L) ^ 3 = 96 ^ 3 := by
      push_cast
      congr 1
      field_simp
      norm_num
    rw [h96] at hcard
    rw [mul_assoc (96 ^ 3 : ℝ)]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- One step of the iteration. -/
theorem stateRange_step {c : ℝ} (hc : 0 ≤ c) (hfar : FarOdds β c) {h η : ℝ} {L : ℕ} (hL : 1 ≤ L)
    (hη : 0 ≤ η) (hηC : η * (96 ^ 3 * (2 * (Real.exp c * (Real.exp c - 1)))) ≤ 1 / 2)
    (hcontr : ∀ (x : Site) (a : ℕ) (B : Finset Site) (F : (Site → Bool) → ℝ), 1 ≤ a → a ≤ L →
      B ⊆ closedCube x a → IsLocal F → Monotone F →
      DependsOn F ((closedCube x (8 * L) : Finset Site) : Set Site)ᶜ →
      stateRange β (constField h) B F
        ≤ η * √(avg β L / avg β a) * stateRange β (constField h) (closedCube x (8 * L)) F)
    {F : (Site → Bool) → ℝ} (hF : IsLocal F) (hmono : Monotone F) {x : Site}
    (hdep : DependsOn F ((closedCube x (32 * L) : Finset Site) : Set Site)ᶜ) {a : ℕ} (ha : 1 ≤ a)
    (haL : a ≤ L) {B : Finset Site} (hB : B ⊆ closedCube x a) {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY : ∀ z, dist z x = ((24 * L : ℕ) : ℝ) → stateRange β (constField h) (closedCube z L) F ≤ Y) :
    stateRange β (constField h) B F ≤ 1 / 2 * √(avg β L / avg β a) * Y := by
  have h1 := hcontr x a B F ha haL hB hF hmono (dependsOn_mono_set (Set.compl_subset_compl.mpr
    (coe_subset.mpr (closedCube_mono x (by omega)))) hdep)
  have h2 := stateRange_cube_le hβ hplus hc hfar (constField h) x hL hF hmono hdep hY hY0
  have hs := Real.sqrt_nonneg (avg β L / avg β a)
  calc _ ≤ _ := h1
    _ ≤ η * √(avg β L / avg β a) * (96 ^ 3 * (2 * (Real.exp c * (Real.exp c - 1))) * Y) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = η * (96 ^ 3 * (2 * (Real.exp c * (Real.exp c - 1)))) * (√(avg β L / avg β a) * Y) := by ring
    _ ≤ 1 / 2 * (√(avg β L / avg β a) * Y) := mul_le_mul_of_nonneg_right hηC (by positivity)
    _ = _ := by ring

/-- The iteration: `F` depends on the spins in `U`, and `ρ` is the distance from `U` at which the
ranges on cubes of radius `L` are at most `Y`. -/
theorem stateRange_decay {c : ℝ} (hc : 0 ≤ c) (hfar : FarOdds β c) {h η : ℝ} {L : ℕ} (hL : 1 ≤ L)
    (hη : 0 ≤ η) (hηC : η * (96 ^ 3 * (2 * (Real.exp c * (Real.exp c - 1)))) ≤ 1 / 2)
    (hcontr : ∀ (x : Site) (a : ℕ) (B : Finset Site) (F : (Site → Bool) → ℝ), 1 ≤ a → a ≤ L →
      B ⊆ closedCube x a → IsLocal F → Monotone F →
      DependsOn F ((closedCube x (8 * L) : Finset Site) : Set Site)ᶜ →
      stateRange β (constField h) B F
        ≤ η * √(avg β L / avg β a) * stateRange β (constField h) (closedCube x (8 * L)) F)
    {F : (Site → Bool) → ℝ} (hmono : Monotone F) {U : Finset Site}
    (hU : DependsOn F (U : Set Site)) {ρ : ℝ} (hρ : 32 * (L : ℝ) < ρ) {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY : ∀ z, (∀ u ∈ U, ρ ≤ dist u z) → stateRange β (constField h) (closedCube z L) F ≤ Y)
    (k : ℕ) {x : Site} (hx : ∀ u ∈ U, ρ + 24 * (k + 1) * L ≤ dist u x) {a : ℕ} (ha : 1 ≤ a)
    (haL : a ≤ L) {B : Finset Site} (hB : B ⊆ closedCube x a) :
    stateRange β (constField h) B F ≤ √(avg β L / avg β a) * ((1 / 2) ^ (k + 1) * Y) := by
  have hF : IsLocal F := isLocal_of_dependsOn hU
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hdep : ∀ x : Site, (∀ u ∈ U, ρ ≤ dist u x) →
      DependsOn F ((closedCube x (32 * L) : Finset Site) : Set Site)ᶜ := fun x hx =>
    dependsOn_mono_set (fun u hu hmem => by
      have h1 := mem_closedCube.mp (mem_coe.mp hmem)
      have h2 := hx u hu
      push_cast at h1
      linarith) hU
  have hstep : ∀ (z x : Site), dist z x = ((24 * L : ℕ) : ℝ) → ∀ r : ℝ,
      (∀ u ∈ U, r + 24 * L ≤ dist u x) → ∀ u ∈ U, r ≤ dist u z := fun z x hz r hr u hu => by
    have h1 := dist_triangle u z x
    rw [hz] at h1
    push_cast at h1
    linarith [hr u hu]
  have hcubes : ∀ (k : ℕ) (x : Site), (∀ u ∈ U, ρ + 24 * k * L ≤ dist u x) →
      stateRange β (constField h) (closedCube x L) F ≤ (1 / 2) ^ k * Y := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hY x (by simpa using hx)
    | succ k ih =>
      intro x hx
      have hx' : ∀ u ∈ U, ρ + 24 * k * L + 24 * L ≤ dist u x := fun u hu =>
        le_trans (le_of_eq (by push_cast; ring)) (hx u hu)
      have h1 := stateRange_step hβ hplus hc hfar hL hη hηC hcontr hF hmono
        (hdep x fun u hu => le_trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hL0.le])
          (hx' u hu)) hL le_rfl (B := closedCube x L) Subset.rfl
        (Y := (1 / 2) ^ k * Y) (by positivity) fun z hz => ih z (hstep z x hz _ hx')
      rw [div_self (avg_pos hβ hL).ne', Real.sqrt_one, mul_one] at h1
      exact h1.trans (le_of_eq (by rw [pow_succ]; ring))
  have hx' : ∀ u ∈ U, ρ + 24 * k * L + 24 * L ≤ dist u x := fun u hu =>
    le_trans (le_of_eq (by ring)) (hx u hu)
  have h1 := stateRange_step hβ hplus hc hfar hL hη hηC hcontr hF hmono
    (hdep x fun u hu => le_trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hL0.le])
      (hx' u hu)) ha haL hB
    (Y := (1 / 2) ^ k * Y) (by positivity) fun z hz => hcubes k z (hstep z x hz _ hx')
  exact h1.trans (le_of_eq (by rw [pow_succ]; ring))

/-- The indicator of a constant assignment with the sign that makes it increasing. -/
noncomputable def signedAgree (U : Finset Site) (e : Bool) (σ : Site → Bool) : ℝ :=
  (if e then 1 else -1) * agreeOn U (fun _ => e) σ

omit hβ hplus in
theorem signedAgree_mono (U : Finset Site) (e : Bool) : Monotone (signedAgree U e) := by
  intro σ τ h
  cases e with
  | true => simpa [signedAgree] using agreeOn_true_mono (U : Set Site) h
  | false => simpa [signedAgree] using agreeOn_false_anti (U : Set Site) h

omit hβ hplus in
theorem dependsOn_signedAgree (U : Finset Site) (e : Bool) :
    DependsOn (signedAgree U e) (U : Set Site) := by
  intro σ τ h
  have h1 : (∀ x ∈ (U : Set Site), σ x = e) ↔ ∀ x ∈ (U : Set Site), τ x = e :=
    forall₂_congr fun x hx => by rw [h x hx]
  by_cases hh : ∀ x ∈ (U : Set Site), σ x = e
  · simp only [signedAgree, agreeOn_of_agree hh, agreeOn_of_agree (h1.mp hh)]
  · simp only [signedAgree, agreeOn_of_not hh, agreeOn_of_not fun h' => hh (h1.mpr h')]

/-- The range of a constant assignment of `U` over the assignments of `Q`, from a bound for the
odds. -/
theorem stateRange_signedAgree_le (g : Site → ℝ) {U Q : Finset Site} (hUQ : Disjoint U Q) {b : ℝ}
    (hb : OddsBound β U Q b) (e : Bool) :
    stateRange β g Q (signedAgree U e)
      ≤ 2 * (Real.exp b * (Real.exp b - 1)) * stateExpect β g (agreeOn U fun _ => e) := by
  have hloc : IsLocal (signedAgree U e) := isLocal_of_dependsOn (dependsOn_signedAgree U e)
  have hagree : Continuous (agreeOn (U : Set Site) fun _ => e) := by
    have : (agreeOn (U : Set Site) fun _ => e)
        = fun σ => (if e then 1 else -1) * signedAgree U e σ := by
      funext σ; cases e <;> simp [signedAgree]
    rw [this]
    exact continuous_const.mul hloc.continuous
  refine le_of_tendsto_of_tendsto (tendsto_boxRange_cube hβ hplus g Q hloc.continuous)
    ((tendsto_boxExpect_cube hβ hplus g hagree).const_mul _) ?_
  obtain ⟨N, hN⟩ := exists_cube_superset (U ∪ Q)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hU : U ⊆ cube n := fun y hy => hN n hn (mem_union_left _ hy)
  have hQ : Q ⊆ cube n := fun y hy => hN n hn (mem_union_right _ hy)
  set m := boxExpect β (cube n) g (agreeOn U fun _ => e) with hm
  have hm0 : 0 < m := boxExpect_agreeOn_pos _ _ _ hU _
  have hone : ∀ e' : Bool, |boxPin β (cube n) g Q (fun _ => e') (agreeOn U fun _ => e) - m|
      ≤ Real.exp b * (Real.exp b - 1) * m := by
    intro e'
    have h1 := abs_step_le hβ hQ (T := Q) Subset.rfl hU hUQ hb hb g (fun _ => e') (fun _ => e)
      (P := ∅) (empty_subset Q)
    rw [coe_empty, Set.empty_union] at h1
    have hdiv : ∀ P : Set Site, boxPin β (cube n) g P (fun _ => e')
        (fun σ => agreeOn U (fun _ => e) σ / m)
        = boxPin β (cube n) g P (fun _ => e') (agreeOn U fun _ => e) / m := fun P => by
      simp only [boxPin, pinMean, div_eq_mul_inv]
      rw [mul_right_comm]
      congr 1
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ => by ring
    have hempty : boxPin β (cube n) g ∅ (fun _ => e') (agreeOn U fun _ => e) = m := by
      rw [boxPin, Set.preimage_empty, pinMean_empty]; rfl
    rw [← hm, hdiv, hdiv, hempty, div_self hm0.ne', div_sub_one hm0.ne', abs_div,
      abs_of_pos hm0, div_le_iff₀ hm0] at h1
    exact h1
  have hsigned : ∀ e' : Bool, boxPin β (cube n) g Q (fun _ => e') (signedAgree U e)
      = (if e then 1 else -1) * boxPin β (cube n) g Q (fun _ => e') (agreeOn U fun _ => e) := by
    intro e'
    simp only [boxPin, pinMean, signedAgree]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by ring
  have ht := abs_le.mp (hone true)
  have hf := abs_le.mp (hone false)
  rw [boxRange, hsigned, hsigned]
  cases e with
  | true => simp only [if_true]; linarith [ht.2, hf.1]
  | false => simp only [Bool.false_eq_true, if_false]; linarith [ht.1, hf.2]

/-- The correlation of an increasing function with a constant assignment is at most its range. -/
theorem abs_mean_agree_sub_le (g : Site → ℝ) (V : Finset Site) (e : Bool) {F : (Site → Bool) → ℝ}
    (hF : Continuous F) (hmono : Monotone F) :
    |stateExpect β g (fun σ => agreeOn V (fun _ => e) σ * F σ)
        - stateExpect β g (agreeOn V fun _ => e) * stateExpect β g F|
      ≤ stateRange β g V F * stateExpect β g (agreeOn V fun _ => e) := by
  have hlocal : ∀ e, IsLocal (signedAgree V e) := fun e =>
    isLocal_of_dependsOn (dependsOn_signedAgree V e)
  have hagree : ∀ e, Continuous (agreeOn (V : Set Site) fun _ => e) := fun e => by
    have : (agreeOn (V : Set Site) fun _ => e)
        = fun σ => (if e then 1 else -1) * signedAgree V e σ := by
      funext σ; cases e <;> simp [signedAgree]
    rw [this]
    exact continuous_const.mul (hlocal e).continuous
  have hpos : ∀ e, 0 < stateExpect β g (agreeOn V fun _ => e) := fun e =>
    stateExpect_agreeOn_pos (β := β) hβ hplus g
      (l := atTop) (Λ := fun n : ℕ => cube n) (G := fun _ => g)
      (fun m => eventually_cube_subset m) (fun _ => Eventually.of_forall fun _ _ _ => rfl) V e
  have hrange : stateRange β g V F
      = stateExpect β g (fun σ => agreeOn V (fun _ => true) σ * F σ)
          / stateExpect β g (agreeOn V fun _ => true)
        - stateExpect β g (fun σ => agreeOn V (fun _ => false) σ * F σ)
          / stateExpect β g (agreeOn V fun _ => false) := by
    rw [stateRange, pinnedRange, setIntegral_agree, setIntegral_agree]; rfl
  have hcovT : 0 ≤ stateExpect β g (fun σ => agreeOn V (fun _ => true) σ * F σ)
      - stateExpect β g (agreeOn V fun _ => true) * stateExpect β g F := by
    rw [← covar_eq β g (hagree true) hF]
    exact covar_nonneg hβ hplus g (hagree true) hF (agreeOn_true_mono _) hmono
  have hcovF : stateExpect β g (fun σ => agreeOn V (fun _ => false) σ * F σ)
      - stateExpect β g (agreeOn V fun _ => false) * stateExpect β g F ≤ 0 := by
    have h1 := covar_nonneg hβ hplus g (hlocal false).continuous hF (signedAgree_mono V false) hmono
    rw [covar_eq β g (hlocal false).continuous hF] at h1
    have e1 : (fun σ => signedAgree V false σ * F σ)
        = fun σ => -(agreeOn V (fun _ => false) σ * F σ) := by
      funext σ; simp [signedAgree]
    have e2 : signedAgree V false = fun σ => -agreeOn V (fun _ => false) σ := by
      funext σ; simp [signedAgree]
    rw [e1, e2] at h1
    simp only [stateExpect, integral_neg] at h1 ⊢
    linarith
  set pT := stateExpect β g (agreeOn V fun _ => true)
  set pF := stateExpect β g (agreeOn V fun _ => false)
  set m := stateExpect β g F
  have hT := hpos true
  have hFp := hpos false
  have h1 : m ≤ stateExpect β g (fun σ => agreeOn V (fun _ => true) σ * F σ) / pT := by
    rw [le_div_iff₀ hT]; linarith
  have h2 : stateExpect β g (fun σ => agreeOn V (fun _ => false) σ * F σ) / pF ≤ m := by
    rw [div_le_iff₀ hFp]; linarith
  cases e with
  | true =>
    have h3 : stateExpect β g (fun σ => agreeOn V (fun _ => true) σ * F σ)
        = stateExpect β g (fun σ => agreeOn V (fun _ => true) σ * F σ) / pT * pT :=
      (div_mul_cancel₀ _ hT.ne').symm
    rw [abs_of_nonneg hcovT, hrange]
    have h4 := mul_le_mul_of_nonneg_right h2 hT.le
    linarith
  | false =>
    have h3 : stateExpect β g (fun σ => agreeOn V (fun _ => false) σ * F σ)
        = stateExpect β g (fun σ => agreeOn V (fun _ => false) σ * F σ) / pF * pF :=
      (div_mul_cancel₀ _ hFp.ne').symm
    rw [abs_of_nonpos hcovF, hrange]
    have h4 := mul_le_mul_of_nonneg_right h1 hFp.le
    linarith

end State

end IsingMag

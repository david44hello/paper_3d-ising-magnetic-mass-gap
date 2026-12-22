-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Odds

/-!
# The lattice condition and positivity for the infinite-volume state

The masses of the assignments of finitely many spins are positive and satisfy the lattice condition of
Fortuin, Kasteleyn and Ginibre, first in finite boxes and then in infinite volume.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

section Abstract

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- The marginal weights of a spin weight satisfy the lattice condition. -/
theorem sum_agree_super {w : (V → Bool) → ℝ} (hw : IsSpinWeight w) (S : Set V) (τ τ' : V → Bool) :
    (∑ σ : V → Bool, if ∀ x ∈ S, σ x = τ x then w σ else 0)
        * (∑ σ : V → Bool, if ∀ x ∈ S, σ x = τ' x then w σ else 0)
      ≤ (∑ σ : V → Bool, if ∀ x ∈ S, σ x = (τ ⊓ τ') x then w σ else 0)
        * ∑ σ : V → Bool, if ∀ x ∈ S, σ x = (τ ⊔ τ') x then w σ else 0 := by
  classical
  let f (η σ : V → Bool) : ℝ :=
    if ∀ x ∈ S, σ x = η x then w σ else 0
  have hnonneg (η : V → Bool) : 0 ≤ f η := by
    intro σ
    dsimp only [f]
    split_ifs
    · exact (hw.pos σ).le
    · exact le_rfl
  have hpoint (a b : V → Bool) :
      f τ a * f τ' b ≤ f (τ ⊓ τ') (a ⊓ b) * f (τ ⊔ τ') (a ⊔ b) := by
    by_cases ha : ∀ x ∈ S, a x = τ x
    · by_cases hb : ∀ x ∈ S, b x = τ' x
      · have hmeet : ∀ x ∈ S, (a ⊓ b) x = (τ ⊓ τ') x := by
          intro x hx
          simp only [Pi.inf_apply, ha x hx, hb x hx]
        have hjoin : ∀ x ∈ S, (a ⊔ b) x = (τ ⊔ τ') x := by
          intro x hx
          simp only [Pi.sup_apply, ha x hx, hb x hx]
        simp only [f, if_pos ha, if_pos hb, if_pos hmeet, if_pos hjoin]
        exact hw.super a b
      · have hz : f τ' b = 0 := by
          simp only [f, if_neg hb]
        rw [hz, mul_zero]
        exact mul_nonneg (hnonneg _ _) (hnonneg _ _)
    · have hz : f τ a = 0 := by
        simp only [f, if_neg ha]
      rw [hz, zero_mul]
      exact mul_nonneg (hnonneg _ _) (hnonneg _ _)
  change (∑ σ, f τ σ) * (∑ σ, f τ' σ) ≤
    (∑ σ, f (τ ⊓ τ') σ) * ∑ σ, f (τ ⊔ τ') σ
  exact four_functions_theorem_univ
    (f₁ := f τ) (f₂ := f τ')
    (f₃ := f (τ ⊓ τ')) (f₄ := f (τ ⊔ τ'))
    (hnonneg τ) (hnonneg τ') (hnonneg (τ ⊓ τ')) (hnonneg (τ ⊔ τ')) hpoint

end Abstract

variable {β : ℝ}

/-- The lattice condition in a finite box. -/
theorem boxExpect_agreeOn_super (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site → ℝ) {S : Finset Site}
    (hS : S ⊆ Λ) (τ τ' : Site → Bool) :
    boxExpect β Λ g (agreeOn S τ) * boxExpect β Λ g (agreeOn S τ')
      ≤ boxExpect β Λ g (agreeOn S (τ ⊓ τ')) * boxExpect β Λ g (agreeOn S (τ ⊔ τ')) := by
  classical
  let T : Set Λ := {v | (v : Site) ∈ S}
  let W : (Λ → Bool) → ℝ :=
    weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u)
  have hagree (η : Site → Bool) (σ : Λ → Bool) :
      (∀ x ∈ (S : Set Site), extend Λ σ x = η x) ↔
        ∀ v ∈ T, σ v = η v := by
    constructor
    · intro h v hv
      simpa only [extend, dif_pos v.property] using h v hv
    · intro h x hx
      have hv : (⟨x, hS hx⟩ : Λ) ∈ T := hx
      simpa only [extend, dif_pos (hS hx)] using h ⟨x, hS hx⟩ hv
  have hexpect (η : Site → Bool) :
      boxExpect β Λ g (agreeOn S η) =
        (∑ σ : Λ → Bool, if ∀ v ∈ T, σ v = η v then W σ else 0) /
          partitionFn (fun u v : Λ => coupling β u v) (fun u : Λ => g u) := by
    simp only [boxExpect, gibbsMean, agreeOn]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    rw [hagree η σ]
    split_ifs <;> simp [W]
  have hsuper := sum_agree_super (isSpinWeight_box hβ Λ g) T
    (fun v : Λ => τ v) (fun v : Λ => τ' v)
  have hZ := partitionFn_pos
    (fun u v : Λ => coupling β u v) (fun u : Λ => g u)
  rw [hexpect τ, hexpect τ', hexpect (τ ⊓ τ'), hexpect (τ ⊔ τ')]
  rw [div_mul_div_comm, div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (mul_nonneg hZ.le hZ.le)
  simp only [Pi.inf_apply, Pi.sup_apply] at hsuper ⊢
  convert hsuper using 1 <;>
    congr 1 <;>
    apply Finset.sum_congr rfl <;>
    intro σ _ <;>
    split_ifs <;> rfl

private theorem exists_positive_separation (x : Site) (S : Finset Site) (hx : x ∉ S) :
    ∃ c : ℝ, 0 < c ∧ ∀ d ∈ S, c ≤ dist x d := by
  classical
  revert hx
  induction S using Finset.induction_on with
  | empty =>
      intro _
      refine ⟨1, zero_lt_one, ?_⟩
      simp
  | @insert y S hy ih =>
      intro hx
      have hxS : x ∉ S := fun h => hx (Finset.mem_insert_of_mem h)
      have hxy : x ≠ y := by
        intro h
        exact hx (Finset.mem_insert.mpr (Or.inl h))
      obtain ⟨c, hc, hcd⟩ := ih hxS
      have hdist : 0 < dist x y := dist_pos.mpr hxy
      refine ⟨min (dist x y) c, by positivity, ?_⟩
      intro d hd
      rcases Finset.mem_insert.mp hd with hdy | hd
      · subst d
        exact min_le_left _ _
      · exact (min_le_right _ _).trans (hcd d hd)

/-- The mass of an assignment stays away from zero as the box grows. -/
theorem exists_assignment_lower (hβ : 0 ≤ β) (hodds : ConditionalOdds β (avg β)) (g : Site → ℝ)
    (S : Finset Site) (τ : Site → Bool) :
    ∃ a : ℝ, 0 < a ∧ ∀ Λ : Finset Site, (∀ x ∈ S, openCube x 1 ⊆ Λ) → S ⊆ Λ →
      a ≤ boxExpect β Λ g (agreeOn S τ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨1, zero_lt_one, ?_⟩
      intro Λ _ _
      simp [boxExpect, agreeOn, gibbsMean_const]
  | @insert x S hx ih =>
      obtain ⟨a₂, ha₂, hlower₂⟩ := ih
      obtain ⟨a₁, ha₁, hlower₁⟩ := exists_plus_prob_lower hβ g x
      obtain ⟨c, hc, hsep⟩ := exists_positive_separation x S hx
      obtain ⟨C, hC⟩ := hodds.bounded_ratio c 1 hc zero_lt_one
      refine ⟨Real.exp (-C) * (a₁ * a₂),
        mul_pos (Real.exp_pos _) (mul_pos ha₁ ha₂), ?_⟩
      intro Λ hneigh hSΛ
      have hxΛ : x ∈ Λ := hSΛ (Finset.mem_insert_self x S)
      have hDΛ : S ⊆ Λ := fun d hd => hSΛ (Finset.mem_insert_of_mem hd)
      have hBΛ : ({x} : Finset Site) ⊆ Λ := Finset.singleton_subset_iff.mpr hxΛ
      have hdisj : Disjoint ({x} : Finset Site) S :=
        Finset.disjoint_singleton_left.mpr hx
      have hlog := hC Λ {x} S g τ hBΛ hDΛ hdisj 1 (by norm_num)
        (by
          intro b hb b' hb'
          obtain rfl := Finset.mem_singleton.mp hb
          obtain rfl := Finset.mem_singleton.mp hb'
          simp)
        (by
          intro b hb d hd
          obtain rfl := Finset.mem_singleton.mp hb
          simpa using hsep d hd)
      have hp₁ : a₁ ≤ boxExpect β Λ g (agreeOn ({x} : Finset Site) τ) := by
        have hp := hlower₁ Λ g (hneigh x (Finset.mem_insert_self x S)) rfl
        have heq :
            agreeOn ({x} : Finset Site) τ = agreeOn {x} (fun _ => τ x) := by
          funext σ
          simp [agreeOn]
        rw [heq]
        cases hτ : τ x with
        | false =>
            simpa only [hτ] using hp.2
        | true =>
            simpa only [hτ] using hp.1
      have hp₂ : a₂ ≤ boxExpect β Λ g (agreeOn S τ) :=
        hlower₂ Λ (fun y hy => hneigh y (Finset.mem_insert_of_mem hy)) hDΛ
      have hpB : 0 < boxExpect β Λ g (agreeOn ({x} : Finset Site) τ) :=
        lt_of_lt_of_le ha₁ hp₁
      have hpD : 0 < boxExpect β Λ g (agreeOn S τ) :=
        lt_of_lt_of_le ha₂ hp₂
      have hpI :
          0 < boxExpect β Λ g (agreeOn (insert x S : Finset Site) τ) :=
        boxExpect_agreeOn_pos β Λ g (fun y hy => hSΛ hy) τ
      have huni : ({x} : Finset Site) ∪ S = insert x S := by
        ext d
        simp
      simp only [logOdds, huni, ← boxExpect_agreeOn] at hlog
      have hlo :
          -C ≤ Real.log
            (boxExpect β Λ g (agreeOn (insert x S : Finset Site) τ) /
              (boxExpect β Λ g (agreeOn ({x} : Finset Site) τ) *
                boxExpect β Λ g (agreeOn S τ))) :=
        (abs_le.mp hlog).1
      have hexp :
          Real.exp (-C) ≤
            boxExpect β Λ g (agreeOn (insert x S : Finset Site) τ) /
              (boxExpect β Λ g (agreeOn ({x} : Finset Site) τ) *
                boxExpect β Λ g (agreeOn S τ)) :=
        (Real.le_log_iff_exp_le (div_pos hpI (mul_pos hpB hpD))).mp hlo
      have hmass :
          Real.exp (-C) *
              (boxExpect β Λ g (agreeOn ({x} : Finset Site) τ) *
                boxExpect β Λ g (agreeOn S τ)) ≤
            boxExpect β Λ g (agreeOn (insert x S : Finset Site) τ) :=
        (le_div_iff₀ (mul_pos hpB hpD)).mp hexp
      have hmul :
          a₁ * a₂ ≤
            boxExpect β Λ g (agreeOn ({x} : Finset Site) τ) *
              boxExpect β Λ g (agreeOn S τ) :=
        mul_le_mul hp₁ hp₂ ha₂.le hpB.le
      exact (mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le).trans hmass

private theorem assignmentMass_eq_integral_agreeOn
    (μ : Measure (Site → Bool)) [IsFiniteMeasure μ]
    (S : Finset Site) (τ : Site → Bool) :
    assignmentMass μ S τ = ∫ σ, agreeOn S τ σ ∂μ := by
  classical
  have hmeas :
      MeasurableSet {σ : Site → Bool | ∀ x ∈ S, σ x = τ x} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun x =>
      MeasurableSet.iInter fun _ =>
        measurableSet_eq_fun (measurable_pi_apply x) measurable_const
  have hind :
      agreeOn (S : Set Site) τ =
        {σ : Site → Bool | ∀ x ∈ S, σ x = τ x}.indicator
          (fun _ => (1 : ℝ)) := by
    funext σ
    simp only [agreeOn, Set.indicator_apply, Set.mem_setOf_eq, Finset.mem_coe]
  rw [hind, integral_indicator hmeas]
  simp [assignmentMass, Measure.real]

private theorem tendsto_assignmentMass_cube
    (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (g : Site → ℝ) (S : Finset Site) (τ : Site → Bool) :
    Tendsto
      (fun n => assignmentMass (boxLaw β (cube n) g : Measure (Site → Bool)) S τ)
      atTop
      (𝓝 (assignmentMass (fieldState β g : Measure (Site → Bool)) S τ)) := by
  rw [assignmentMass_eq_integral_agreeOn
    (fieldState β g : Measure (Site → Bool)) S τ]
  simpa only [boxExpect_agreeOn] using
    (tendsto_boxExpect_cube hβ hplus g (isLocal_agreeOn S τ).continuous)

/-- Positivity in infinite volume. -/
theorem state_assignment_pos (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (hodds : ConditionalOdds β (avg β)) (g : Site → ℝ) (S : Finset Site) (τ : Site → Bool) :
    0 < assignmentMass (fieldState β g : Measure (Site → Bool)) S τ := by
  classical
  obtain ⟨a, ha, hlower⟩ := exists_assignment_lower hβ hodds g S τ
  obtain ⟨N, hN⟩ :=
    exists_cube_superset (S ∪ S.biUnion (fun x => openCube x 1))
  have hbound : ∀ᶠ n : ℕ in atTop,
      a ≤ assignmentMass (boxLaw β (cube n) g : Measure (Site → Bool)) S τ := by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [← boxExpect_agreeOn]
    apply hlower (cube n)
    · intro x hx y hy
      exact hN n hn
        (Finset.mem_union.mpr
          (Or.inr (Finset.mem_biUnion.mpr ⟨x, hx, hy⟩)))
    · intro x hx
      exact hN n hn (Finset.mem_union.mpr (Or.inl hx))
  have hle : a ≤ assignmentMass (fieldState β g : Measure (Site → Bool)) S τ :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_assignmentMass_cube hβ hplus g S τ) hbound
  exact lt_of_lt_of_le ha hle

/-- The lattice condition in infinite volume. -/
theorem state_assignment_super (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (g : Site → ℝ) (S : Finset Site) (τ τ' : Site → Bool) :
    assignmentMass (fieldState β g : Measure (Site → Bool)) S τ
        * assignmentMass (fieldState β g : Measure (Site → Bool)) S τ'
      ≤ assignmentMass (fieldState β g : Measure (Site → Bool)) S (τ ⊓ τ')
        * assignmentMass (fieldState β g : Measure (Site → Bool)) S (τ ⊔ τ') := by
  obtain ⟨N, hN⟩ := exists_cube_superset S
  have hineq : ∀ᶠ n : ℕ in atTop,
      assignmentMass (boxLaw β (cube n) g : Measure (Site → Bool)) S τ
          * assignmentMass (boxLaw β (cube n) g : Measure (Site → Bool)) S τ'
        ≤ assignmentMass (boxLaw β (cube n) g : Measure (Site → Bool)) S (τ ⊓ τ')
          * assignmentMass (boxLaw β (cube n) g : Measure (Site → Bool)) S (τ ⊔ τ') := by
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa only [boxExpect_agreeOn] using
      (boxExpect_agreeOn_super hβ (cube n) g (hN n hn) τ τ')
  exact le_of_tendsto_of_tendsto
    ((tendsto_assignmentMass_cube hβ hplus g S τ).mul
      (tendsto_assignmentMass_cube hβ hplus g S τ'))
    ((tendsto_assignmentMass_cube hβ hplus g S (τ ⊓ τ')).mul
      (tendsto_assignmentMass_cube hβ hplus g S (τ ⊔ τ')))
    hineq

end IsingMag

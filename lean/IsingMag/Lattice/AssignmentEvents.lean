-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Finite
public import IsingMag.Lattice.Riemann
public import IsingMag.Lattice.CrossRatios
public import IsingMag.Definitions

/-!
# From constant assignments to all events on two finite sets

For a law on spin configurations with positive masses and the lattice condition, bounds for the four
constant assignments of two disjoint finite sets give bounds for all pairs of events on the two sets.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace IsingMag

/-- Every assignment of finitely many spins has positive mass, and the masses satisfy the lattice
condition of Fortuin, Kasteleyn and Ginibre. -/
structure IsLatticeLaw (μ : Measure (Site → Bool)) : Prop where
  pos : ∀ (S : Finset Site) (τ : Site → Bool), 0 < assignmentMass μ S τ
  super : ∀ (S : Finset Site) (τ τ' : Site → Bool),
    assignmentMass μ S τ * assignmentMass μ S τ'
      ≤ assignmentMass μ S (τ ⊓ τ') * assignmentMass μ S (τ ⊔ τ')

variable {μ : Measure (Site → Bool)} [IsProbabilityMeasure μ]

private def assignmentGlue (V D : Finset Site)
    (i : V → Bool) (j : D → Bool) (x : Site) : Bool :=
  if hx : x ∈ V then i ⟨x, hx⟩
  else if hx : x ∈ D then j ⟨x, hx⟩
  else true

private theorem assignmentGlue_inf (V D : Finset Site)
    (i i' : V → Bool) (j j' : D → Bool) :
    assignmentGlue V D (i ⊓ i') (j ⊓ j') =
      assignmentGlue V D i j ⊓ assignmentGlue V D i' j' := by
  funext x
  by_cases hxV : x ∈ V <;> by_cases hxD : x ∈ D <;>
    simp [assignmentGlue, hxV, hxD]

private theorem assignmentGlue_sup (V D : Finset Site)
    (i i' : V → Bool) (j j' : D → Bool) :
    assignmentGlue V D (i ⊔ i') (j ⊔ j') =
      assignmentGlue V D i j ⊔ assignmentGlue V D i' j' := by
  funext x
  by_cases hxV : x ∈ V <;> by_cases hxD : x ∈ D <;>
    simp [assignmentGlue, hxV, hxD]

private theorem assignmentGlue_event (V D : Finset Site) (hVD : Disjoint V D)
    (i : V → Bool) (j : D → Bool) :
    {σ : Site → Bool | ∀ x ∈ V ∪ D, σ x = assignmentGlue V D i j x} =
      {σ : Site → Bool | ∀ x : V, σ x = i x} ∩
        {σ : Site → Bool | ∀ x : D, σ x = j x} := by
  ext σ
  constructor
  · intro hσ
    constructor
    · intro x
      have hx := hσ x (Finset.mem_union.mpr (Or.inl x.property))
      simpa [assignmentGlue, x.property] using hx
    · intro x
      have hxV : (x : Site) ∉ V := by
        intro hx
        exact (Finset.disjoint_left.mp hVD) hx x.property
      have hx := hσ x (Finset.mem_union.mpr (Or.inr x.property))
      simpa [assignmentGlue, hxV, x.property] using hx
  · rintro ⟨hi, hj⟩ x hx
    rcases Finset.mem_union.mp hx with hxV | hxD
    · simpa [assignmentGlue, hxV] using hi ⟨x, hxV⟩
    · by_cases hxV : x ∈ V
      · simpa [assignmentGlue, hxV] using hi ⟨x, hxV⟩
      · simpa [assignmentGlue, hxV, hxD] using hj ⟨x, hxD⟩

private theorem assignmentGlue_const (ν : Measure (Site → Bool))
    (V D : Finset Site) (hVD : Disjoint V D) (e e' : Bool) :
    assignmentMass ν (V ∪ D)
        (assignmentGlue V D (fun _ => e) (fun _ => e')) =
      ν.real ({σ | ∀ x ∈ V, σ x = e} ∩ {σ | ∀ x ∈ D, σ x = e'}) := by
  unfold assignmentMass
  rw [assignmentGlue_event V D hVD]
  congr 1
  ext σ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hV, hD⟩
    exact ⟨fun x hx => hV ⟨x, hx⟩, fun x hx => hD ⟨x, hx⟩⟩
  · rintro ⟨hV, hD⟩
    exact ⟨fun x => hV x x.property, fun x => hD x x.property⟩

private theorem assignmentGlue_joint {ν : Measure (Site → Bool)}
    (h : IsLatticeLaw ν) (V D : Finset Site) :
    IsJointWeight
      (fun i j => assignmentMass ν (V ∪ D) (assignmentGlue V D i j)) := by
  refine ⟨?_, ?_⟩
  · intro i j
    exact h.pos _ _
  · intro i i' j j'
    simpa only [assignmentGlue_inf, assignmentGlue_sup] using
      h.super (V ∪ D) (assignmentGlue V D i j) (assignmentGlue V D i' j')

private theorem constant_factor_bound {θ : ℝ}
    (h0 : 0 ≤ θ) (hhalf : θ ≤ 1 / 2) :
    (1 + θ) ^ 2 ≤ Real.exp (6 * θ) * (1 - θ) ^ 2 := by
  have hminus : 0 ≤ 1 - θ := by linarith
  have hplus : 0 ≤ 1 + θ := by linarith
  have hlin : 1 ≤ (1 + 2 * θ) * (1 - θ) := by
    have ht : 0 ≤ θ * (1 - 2 * θ) :=
      mul_nonneg h0 (by linarith)
    nlinarith
  have he1 : 1 + θ ≤ Real.exp θ := by
    linarith [Real.add_one_le_exp θ]
  have he2 : 1 + 2 * θ ≤ Real.exp (2 * θ) := by
    linarith [Real.add_one_le_exp (2 * θ)]
  have hthree : 1 + θ ≤ Real.exp (3 * θ) * (1 - θ) := by
    calc
      1 + θ = (1 + θ) * 1 := (mul_one _).symm
      _ ≤ (1 + θ) * ((1 + 2 * θ) * (1 - θ)) :=
        mul_le_mul_of_nonneg_left hlin hplus
      _ = ((1 + θ) * (1 + 2 * θ)) * (1 - θ) := by ring
      _ ≤ (Real.exp θ * Real.exp (2 * θ)) * (1 - θ) := by
        apply mul_le_mul_of_nonneg_right _ hminus
        exact mul_le_mul he1 he2 (by linarith) (Real.exp_pos _).le
      _ = Real.exp (3 * θ) * (1 - θ) := by
        rw [← Real.exp_add, show θ + 2 * θ = 3 * θ by ring]
  have hsquare := mul_le_mul hthree hthree hplus
    (mul_nonneg (Real.exp_pos (3 * θ)).le hminus)
  calc
    (1 + θ) ^ 2 ≤ (Real.exp (3 * θ) * (1 - θ)) ^ 2 := by
      simpa only [pow_two] using hsquare
    _ = (Real.exp (3 * θ) * Real.exp (3 * θ)) * (1 - θ) ^ 2 := by
      ring
    _ = Real.exp (6 * θ) * (1 - θ) ^ 2 := by
      rw [← Real.exp_add, show 3 * θ + 3 * θ = 6 * θ by ring]

private theorem four_corner_bound
    (q : Bool → Bool → ℝ) (a b : Bool → ℝ) {θ : ℝ}
    (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hq : ∀ e e', 0 ≤ q e e')
    (h0 : 0 ≤ θ) (hhalf : θ ≤ 1 / 2)
    (hc : ∀ e e', |q e e' - a e * b e'| ≤ θ * (a e * b e')) :
    q true true * q false false ≤
      Real.exp (6 * θ) * (q true false * q false true) := by
  have hminus : 0 ≤ 1 - θ := by linarith
  have hplus : 0 ≤ 1 + θ := by linarith
  have hab (e e' : Bool) :
      (1 - θ) * (a e * b e') ≤ q e e' ∧
        q e e' ≤ (1 + θ) * (a e * b e') := by
    have H := abs_le.mp (hc e e')
    constructor <;> nlinarith [H.1, H.2]
  let m : ℝ := (a true * b true) * (a false * b false)
  have hm : 0 ≤ m := by
    dsimp only [m]
    exact mul_nonneg (mul_nonneg (ha true) (hb true))
      (mul_nonneg (ha false) (hb false))
  have hupper :
      q true true * q false false ≤ (1 + θ) ^ 2 * m := by
    calc
      q true true * q false false ≤
          ((1 + θ) * (a true * b true)) *
            ((1 + θ) * (a false * b false)) :=
        mul_le_mul (hab true true).2 (hab false false).2
          (hq false false)
          (mul_nonneg hplus (mul_nonneg (ha true) (hb true)))
      _ = (1 + θ) ^ 2 * m := by
        dsimp only [m]
        ring
  have hlower :
      (1 - θ) ^ 2 * m ≤ q true false * q false true := by
    calc
      (1 - θ) ^ 2 * m =
          ((1 - θ) * (a true * b false)) *
            ((1 - θ) * (a false * b true)) := by
        dsimp only [m]
        ring
      _ ≤ q true false * q false true :=
        mul_le_mul (hab true false).1 (hab false true).1
          (mul_nonneg hminus (mul_nonneg (ha false) (hb true)))
          (hq true false)
  calc
    q true true * q false false ≤ (1 + θ) ^ 2 * m := hupper
    _ ≤ (Real.exp (6 * θ) * (1 - θ) ^ 2) * m :=
      mul_le_mul_of_nonneg_right (constant_factor_bound h0 hhalf) hm
    _ = Real.exp (6 * θ) * ((1 - θ) ^ 2 * m) := by ring
    _ ≤ Real.exp (6 * θ) * (q true false * q false true) :=
      mul_le_mul_of_nonneg_left hlower (Real.exp_pos _).le

/-- A cylinder-measurable event on a finite block is specified by a finite set of restrictions. -/
private theorem cylinder_event_finset (V : Finset Site)
    {E : Set (Site → Bool)}
    (hE : MeasurableSet[cylinderEvents (V : Set Site)] E) :
    ∃ A : Finset (V → Bool),
      E = {σ : Site → Bool | (fun x : V => σ x) ∈ A} := by
  classical
  have hle : cylinderEvents (V : Set Site) ≤
      (inferInstance : MeasurableSpace (V → Bool)).comap
        (fun σ : Site → Bool => fun x : V => σ x) := by
    unfold cylinderEvents
    refine iSup₂_le fun x hx => ?_
    intro s hs
    change ∃ t : Set Bool, MeasurableSet t ∧
      (fun σ : Site → Bool => σ x) ⁻¹' t = s at hs
    rcases hs with ⟨t, ht, rfl⟩
    change ∃ u : Set (V → Bool), MeasurableSet u ∧
      (fun σ : Site → Bool => fun y : V => σ y) ⁻¹' u =
        (fun σ : Site → Bool => σ x) ⁻¹' t
    exact ⟨(fun i : V → Bool => i ⟨x, hx⟩) ⁻¹' t,
      ht.preimage (measurable_pi_apply (⟨x, hx⟩ : V)), rfl⟩
  have hEc : MeasurableSet[
      (inferInstance : MeasurableSpace (V → Bool)).comap
        (fun σ : Site → Bool => fun x : V => σ x)] E := by
    apply hle
    exact hE
  change ∃ t : Set (V → Bool), MeasurableSet t ∧
    (fun σ : Site → Bool => fun x : V => σ x) ⁻¹' t = E at hEc
  rcases hEc with ⟨t, _, ht⟩
  refine ⟨Finset.univ.filter (fun i => i ∈ t), ?_⟩
  rw [← ht]
  ext σ
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- Summing selected measurable fibres of a finite-valued map gives their preimage mass. -/
private theorem finite_fiber_mass
    {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [DecidableEq α]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (r : Ω → α) (hr : ∀ a, MeasurableSet {σ | r σ = a})
    (A : Finset α) :
    (∑ a ∈ A, ν.real {σ | r σ = a}) =
      ν.real {σ | r σ ∈ A} := by
  classical
  let f : α → Set Ω := fun a => {σ | r σ = a ∧ a ∈ A}
  have hmeas : ∀ a, MeasurableSet (f a) := by
    intro a
    by_cases ha : a ∈ A
    · simpa [f, ha] using hr a
    · simp [f, ha]
  have hdisj : Pairwise (fun a b => Disjoint (f a) (f b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro σ hσa hσb
    exact hab (hσa.1.symm.trans hσb.1)
  have hcover : (⋃ a, f a) = {σ | r σ ∈ A} := by
    ext σ
    simp only [Set.mem_iUnion, f, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, heq, ha⟩
      simpa only [heq] using ha
    · intro ha
      exact ⟨r σ, rfl, ha⟩
  calc
    (∑ a ∈ A, ν.real {σ | r σ = a}) =
        ∑ a ∈ A, ν.real (f a) := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [f, ha]
    _ = ∑ a, ν.real (f a) := by
      apply Finset.sum_subset (Finset.subset_univ A)
      intro a _ ha
      simp [f, ha]
    _ = ν.real (⋃ a, f a) :=
      (measureReal_iUnion_fintype (μ := ν) hdisj hmeas).symm
    _ = ν.real {σ | r σ ∈ A} := by rw [hcover]

/-- Finite additivity for the assignment atoms selected by two sets of restrictions. -/
private theorem assignment_finset_mass
    (ν : Measure (Site → Bool)) [IsProbabilityMeasure ν]
    {V D : Finset Site} (hVD : Disjoint V D)
    (A : Finset (V → Bool)) (B : Finset (D → Bool)) :
    (∑ i ∈ A, ∑ j ∈ B,
      assignmentMass ν (V ∪ D) (assignmentGlue V D i j)) =
      ν.real
        ({σ : Site → Bool | (fun x : V => σ x) ∈ A} ∩
          {σ : Site → Bool | (fun x : D => σ x) ∈ B}) := by
  classical
  let r : (Site → Bool) → (V → Bool) × (D → Bool) :=
    fun σ => ((fun x : V => σ x), (fun x : D => σ x))
  have hr_meas : Measurable r := by
    dsimp only [r]
    fun_prop
  have hr : ∀ k, MeasurableSet {σ | r σ = k} := by
    intro k
    exact (measurableSet_singleton k).preimage hr_meas
  have hatom (i : V → Bool) (j : D → Bool) :
      assignmentMass ν (V ∪ D) (assignmentGlue V D i j) =
        ν.real {σ | r σ = (i, j)} := by
    unfold assignmentMass
    rw [assignmentGlue_event V D hVD]
    congr 1
    ext σ
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, r,
      Prod.mk.injEq, funext_iff]
  calc
    (∑ i ∈ A, ∑ j ∈ B,
        assignmentMass ν (V ∪ D) (assignmentGlue V D i j)) =
        ∑ i ∈ A, ∑ j ∈ B, ν.real {σ | r σ = (i, j)} := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact hatom i j
    _ = ∑ k ∈ A.product B, ν.real {σ | r σ = k} := by
      exact (Finset.sum_product A B
        (fun k : (V → Bool) × (D → Bool) => ν.real {σ | r σ = k})).symm
    _ = ν.real {σ | r σ ∈ A.product B} :=
      finite_fiber_mass ν r hr (A.product B)
    _ = ν.real
        ({σ : Site → Bool | (fun x : V => σ x) ∈ A} ∩
          {σ : Site → Bool | (fun x : D => σ x) ∈ B}) := by
      congr 1
      ext σ
      change
        ((fun x : V => σ x), (fun x : D => σ x)) ∈ A.product B ↔
          (fun x : V => σ x) ∈ A ∧ (fun x : D => σ x) ∈ B
      exact Finset.mem_product

/-- The finite assignment atoms partition the configuration space; events measurable on each
block are unions of the corresponding restriction fibres. -/
private theorem assignment_event_sums
    (ν : Measure (Site → Bool)) [IsProbabilityMeasure ν]
    {V D : Finset Site} (hVD : Disjoint V D)
    {E F : Set (Site → Bool)}
    (hE : MeasurableSet[cylinderEvents (V : Set Site)] E)
    (hF : MeasurableSet[cylinderEvents (D : Set Site)] F) :
    ∃ (A : Finset (V → Bool)) (B : Finset (D → Bool)),
      (∑ i : V → Bool, ∑ j : D → Bool,
        assignmentMass ν (V ∪ D) (assignmentGlue V D i j)) = 1 ∧
      (∑ i ∈ A, ∑ j : D → Bool,
        assignmentMass ν (V ∪ D) (assignmentGlue V D i j)) = ν.real E ∧
      (∑ i : V → Bool, ∑ j ∈ B,
        assignmentMass ν (V ∪ D) (assignmentGlue V D i j)) = ν.real F ∧
      (∑ i ∈ A, ∑ j ∈ B,
        assignmentMass ν (V ∪ D) (assignmentGlue V D i j)) = ν.real (E ∩ F) := by
  classical
  obtain ⟨A, hEA⟩ := cylinder_event_finset V hE
  obtain ⟨B, hFB⟩ := cylinder_event_finset D hF
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · calc
      _ = ν.real Set.univ := by
        simpa only [Finset.mem_univ, Set.setOf_true, Set.inter_self] using
          assignment_finset_mass ν hVD
            (Finset.univ : Finset (V → Bool))
            (Finset.univ : Finset (D → Bool))
      _ = 1 := by
        change (ν Set.univ).toReal = 1
        rw [measure_univ, ENNReal.toReal_one]
  · rw [hEA]
    simpa only [Finset.mem_univ, Set.setOf_true, Set.inter_univ] using
      assignment_finset_mass ν hVD A (Finset.univ : Finset (D → Bool))
  · rw [hFB]
    simpa only [Finset.mem_univ, Set.setOf_true, Set.univ_inter] using
      assignment_finset_mass ν hVD (Finset.univ : Finset (V → Bool)) B
  · rw [hEA, hFB]
    exact assignment_finset_mass ν hVD A B

/-- **All events on two finite sets.** -/
theorem event_bounds_of_const (h : IsLatticeLaw μ) {V D : Finset Site} (hVD : Disjoint V D) {θ : ℝ}
    (h0 : 0 ≤ θ) (hhalf : θ ≤ 1 / 2)
    (hconst : ∀ e e' : Bool,
      |μ.real ({σ | ∀ x ∈ V, σ x = e} ∩ {σ | ∀ x ∈ D, σ x = e'})
          - μ.real {σ | ∀ x ∈ V, σ x = e} * μ.real {σ | ∀ x ∈ D, σ x = e'}|
        ≤ θ * (μ.real {σ | ∀ x ∈ V, σ x = e} * μ.real {σ | ∀ x ∈ D, σ x = e'}))
    {E F : Set (Site → Bool)} (hE : MeasurableSet[cylinderEvents (V : Set Site)] E)
    (hF : MeasurableSet[cylinderEvents (D : Set Site)] F) :
    Real.exp (-(12 * θ)) * (μ.real E * μ.real F) ≤ μ.real (E ∩ F) ∧
      μ.real (E ∩ F) ≤ Real.exp (12 * θ) * (μ.real E * μ.real F) := by
  let p : (V → Bool) → (D → Bool) → ℝ :=
    fun i j => assignmentMass μ (V ∪ D) (assignmentGlue V D i j)
  have hp : IsJointWeight p := assignmentGlue_joint h V D
  let a : Bool → ℝ := fun e => μ.real {σ | ∀ x ∈ V, σ x = e}
  let b : Bool → ℝ := fun e => μ.real {σ | ∀ x ∈ D, σ x = e}
  have ha : ∀ e, 0 ≤ a e := by
    intro e
    exact ENNReal.toReal_nonneg
  have hb : ∀ e, 0 ≤ b e := by
    intro e
    exact ENNReal.toReal_nonneg
  have hc : ∀ e e',
      |p (fun _ => e) (fun _ => e') - a e * b e'| ≤ θ * (a e * b e') := by
    intro e e'
    dsimp only [p, a, b]
    rw [assignmentGlue_const μ V D hVD e e']
    exact hconst e e'
  have hcross :
      p ⊤ ⊤ * p ⊥ ⊥ ≤ Real.exp (6 * θ) * (p ⊤ ⊥ * p ⊥ ⊤) := by
    exact four_corner_bound
      (fun e e' => p (fun _ => e) (fun _ => e')) a b
      ha hb (fun e e' => (hp.pos _ _).le) h0 hhalf hc
  obtain ⟨A, B, hT, hA, hB, hAB⟩ :=
    assignment_event_sums μ hVD hE hF
  obtain ⟨hu, hl⟩ := event_bounds hp hcross A B
  have h12 : 2 * (6 * θ) = 12 * θ := by ring
  constructor
  · simpa only [p, hT, hA, hB, hAB, mul_one, h12] using hl
  · simpa only [p, hT, hA, hB, hAB, mul_one, h12] using hu

end IsingMag

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PointSteps
public import IsingMag.Lattice.PairingCompare
public import IsingMag.Lattice.PairBounds
public import IsingMag.Lattice.MirrorDecay

/-!
# Exponential decay of the correlation of two groups of spins

Two groups of sites are separated by a gap of length `D ≥ R` in one coordinate.  Then, for all `R ≥ R₀`,
the scaled moment of all spins differs from the product of the scaled moments of the groups by at most
`C exp (-c D / R)` times the pairing weights of the groups.

* `covar_spinBlock_sq_le`: reflection in the middle of the gap and the inequality of Cauchy and Schwarz
  bound the covariance by the reflected moments of each group, with the factor `exp (-2 m μ)`.
* `exists_double_bound`: the reflected moment of a group at distance `R / 8` from the plane is at most a
  constant times the square of its pairing weight.
* `cluster_decay`: the result.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-! ### Products of spins -/

/-- The product of the spins at the sites `y a`, `a ∈ I`. -/
noncomputable def spinBlock (y : ι → Site) (I : Finset ι) (σ : Site → Bool) : ℝ :=
  ∏ a ∈ I, spin (σ (y a))

omit [Fintype ι] [LinearOrder ι] in
theorem continuous_spinBlock (y : ι → Site) (I : Finset ι) : Continuous (spinBlock y I) :=
  continuous_finset_prod _ fun a _ => continuous_spin_apply (y a)

omit [Fintype ι] [LinearOrder ι] in
theorem abs_spinBlock (y : ι → Site) (I : Finset ι) (σ : Site → Bool) : |spinBlock y I σ| = 1 := by
  rw [spinBlock, Finset.abs_prod]
  exact Finset.prod_eq_one fun a _ => abs_spin _

omit [Fintype ι] [LinearOrder ι] in
theorem dominated_spinBlock (y : ι → Site) (I : Finset ι) :
    Dominated (I.image y) (fun _ => 1) (spinBlock y I) := by
  refine dominated_of_bounded (fun σ τ h => ?_) fun σ => (abs_spinBlock y I σ).le
  exact Finset.prod_congr rfl fun a ha => by
    rw [h (y a) (Finset.mem_coe.mpr (Finset.mem_image_of_mem y ha))]

omit [Fintype ι] [LinearOrder ι] in
theorem onRight_spinBlock {y : ι → Site} {I : Finset ι} (hy : ∀ a ∈ I, 0 < y a 0) :
    OnRight (spinBlock y I) := fun σ τ h =>
  Finset.prod_congr rfl fun a ha => by rw [h (y a) (hy a ha)]

theorem norm_mirror (x : Site) : ‖mirror x‖ = ‖x‖ := by
  have h : ∀ x : Site, ‖mirror x‖ ≤ ‖x‖ := fun x => by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_
    simp only [mirror]
    split_ifs
    · rw [norm_neg]; exact norm_le_pi_norm x i
    · exact norm_le_pi_norm x i
  refine le_antisymm (h x) ?_
  have h1 := h (mirror x)
  rwa [mirror_mirror] at h1

theorem mirror_sub (x y : Site) : mirror x - mirror y = mirror (x - y) := by
  funext i
  simp only [mirror, Pi.sub_apply]
  split_ifs
  · ring
  · rfl

/-! ### Reflection in the middle of a gap -/

section State

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

theorem stateExpect_const (β : ℝ) (g : Site → ℝ) (c : ℝ) : stateExpect β g (fun _ => c) = c := by
  simp [stateExpect]

/-- The mean of a product with one centred factor is a covariance. -/
theorem stateExpect_centred_mul (β : ℝ) (g : Site → ℝ) {X Y : (Site → Bool) → ℝ} (hX : Continuous X)
    (hY : Continuous Y) (a : ℝ) :
    stateExpect β g (fun σ => (X σ - a) * (Y σ - stateExpect β g Y)) = covar β g X Y := by
  set m := stateExpect β g Y with hm
  have h1 : (fun σ => (X σ - a) * (Y σ - m))
      = fun σ => (X σ * Y σ - m * X σ) - (a * Y σ - a * m) := by
    funext σ; ring
  have hmul : ∀ (c : ℝ) (F : (Site → Bool) → ℝ), stateExpect β g (fun σ => c * F σ)
      = c * stateExpect β g F := fun c F => integral_const_mul _ _
  have c1 : Continuous fun σ => X σ * Y σ := hX.mul hY
  have c2 : Continuous fun σ => m * X σ := continuous_const.mul hX
  have c3 : Continuous fun σ => a * Y σ := continuous_const.mul hY
  have c4 : Continuous fun _ : Site → Bool => a * m := continuous_const
  have c12 : Continuous fun σ => X σ * Y σ - m * X σ := c1.sub c2
  have c34 : Continuous fun σ => a * Y σ - a * m := c3.sub c4
  rw [h1, stateExpect_sub β g c12 c34, stateExpect_sub β g c1 c2,
    stateExpect_sub β g c3 c4, hmul, hmul, stateExpect_const, covar_eq β g hX hY, ← hm]
  ring

include hβ hplus

theorem stateExpect_spinBlock_nonneg {h : ℝ} (hh : 0 ≤ h) (y : ι → Site) (I : Finset ι) :
    0 ≤ stateExpect β (constField h) (spinBlock y I) :=
  listMoment_nonneg hβ hplus (fun _ => hh) y I

/-- The reflected form of a group that has been moved away from the plane by `m` steps. -/
theorem centred_form_le {h μ : ℝ} (hh : 0 ≤ h) (hμ : 0 < μ)
    (hlim : Tendsto (fun j : ℕ => -Real.log (pairCov β h (axisPoint j)) / j) atTop (𝓝 μ))
    {y : ι → Site} {I : Finset ι} (hy : ∀ a ∈ I, 0 < y a 0) (m : ℕ) :
    mirrorForm β h (fun σ => spinBlock y I σ - stateExpect β (constField h) (spinBlock y I)) (m + m)
      ≤ Real.exp (-(2 * m * μ)) * stateExpect β (constField h)
          fun σ => spinBlock (fun a => mirror (y a)) I σ * spinBlock y I σ := by
  have hc := continuous_spinBlock y I
  have hA : ∀ z ∈ I.image y, 0 < z 0 := fun z hz => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact hy a ha
  have h1 := (mirror_covar_decay hβ hplus hμ hlim (dominated_spinBlock y I) hA m).2
  rw [covar_mirror_eq hβ hplus h hc, two_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have hc' : Continuous (spinBlock (fun a => mirror (y a)) I) := continuous_spinBlock _ I
  change covar β (constField h) (spinBlock (fun a => mirror (y a)) I) (spinBlock y I) ≤ _
  rw [covar_eq β _ hc' hc]
  exact sub_le_self _ (mul_nonneg (stateExpect_spinBlock_nonneg hβ hplus hh _ I)
    (stateExpect_spinBlock_nonneg hβ hplus hh y I))

/-- **The covariance of two groups on both sides of a plane.**  The first group is the mirror image of
the sites `y₁ a + m e₁`, the second group consists of the sites `y₂ a + m e₁`. -/
theorem covar_spinBlock_sq_le {h μ : ℝ} (hh : 0 ≤ h) (hμ : 0 < μ)
    (hlim : Tendsto (fun j : ℕ => -Real.log (pairCov β h (axisPoint j)) / j) atTop (𝓝 μ))
    {y₁ y₂ : ι → Site} {I J : Finset ι} (hy₁ : ∀ a ∈ I, 0 < y₁ a 0) (hy₂ : ∀ a ∈ J, 0 < y₂ a 0)
    (m : ℕ) :
    covar β (constField h) (spinBlock (fun a => mirror (y₁ a + axisPoint m)) I)
        (spinBlock (fun a => y₂ a + axisPoint m) J) ^ 2
      ≤ (Real.exp (-(2 * m * μ)) * stateExpect β (constField h)
            fun σ => spinBlock (fun a => mirror (y₁ a)) I σ * spinBlock y₁ I σ)
        * (Real.exp (-(2 * m * μ)) * stateExpect β (constField h)
            fun σ => spinBlock (fun a => mirror (y₂ a)) J σ * spinBlock y₂ J σ) := by
  -- the centred functions
  let K : (ι → Site) → Finset ι → (Site → Bool) → ℝ := fun y L σ =>
    spinBlock y L σ - stateExpect β (constField h) (spinBlock y L)
  have hKc : ∀ y L, Continuous (K y L) := fun y L =>
    (continuous_spinBlock y L).sub continuous_const
  have hKr : ∀ y L, (∀ a ∈ L, 0 < y a 0) → OnRight (K y L) := fun y L hy σ τ hστ => by
    simp only [K, onRight_spinBlock hy σ τ hστ]
  have hr₁ := (hKr y₁ I hy₁).timeStep m
  have hr₂ := (hKr y₂ J hy₂).timeStep m
  have hc₁ : Continuous fun σ => K y₁ I (timeStep m σ) := (hKc y₁ I).comp (continuous_timeStep m)
  have hc₂ : Continuous fun σ => K y₂ J (timeStep m σ) := (hKc y₂ J).comp (continuous_timeStep m)
  have key := stateExpect_mirror_sq_le hβ hplus h hr₁ hc₁ hr₂ hc₂
  rw [mirrorForm_add hβ hplus h (hKc y₁ I) m m, mirrorForm_add hβ hplus h (hKc y₂ J) m m] at key
  have hmean : stateExpect β (constField h) (spinBlock y₂ J)
      = stateExpect β (constField h) (spinBlock (fun a => y₂ a + axisPoint m) J) :=
    (stateExpect_timeStep hβ hplus h (continuous_spinBlock y₂ J) m).symm
  have hleft : stateExpect β (constField h)
      (fun σ => K y₁ I (timeStep m fun z => σ (mirror z)) * K y₂ J (timeStep m σ))
      = covar β (constField h) (spinBlock (fun a => mirror (y₁ a + axisPoint m)) I)
        (spinBlock (fun a => y₂ a + axisPoint m) J) := by
    rw [← stateExpect_centred_mul β _ (continuous_spinBlock _ I) (continuous_spinBlock _ J)
      (stateExpect β (constField h) (spinBlock y₁ I)), ← hmean]
    rfl
  rw [hleft] at key
  refine key.trans (mul_le_mul (centred_form_le hβ hplus hh hμ hlim hy₁ m)
    (centred_form_le hβ hplus hh hμ hlim hy₂ m) ?_ ?_)
  · rw [← two_mul]
    exact mirrorForm_nonneg hβ hplus h (hKr y₂ J hy₂) (hKc y₂ J) m
  · refine mul_nonneg (Real.exp_pos _).le ?_
    exact stateExpect_mirror_nonneg hβ hplus h (onRight_spinBlock hy₁) (continuous_spinBlock y₁ I)

/-- Translations keep the covariance of two groups. -/
theorem covar_spinBlock_translate (h : ℝ) (z : ι → Site) (I J : Finset ι) (p : Site) :
    covar β (constField h) (spinBlock z I) (spinBlock z J)
      = covar β (constField h) (spinBlock (fun a => z a - p) I)
          (spinBlock (fun a => z a - p) J) := by
  have hI := continuous_spinBlock z I
  have hJ := continuous_spinBlock z J
  have hIJ : Continuous fun σ => spinBlock z I σ * spinBlock z J σ := hI.mul hJ
  rw [covar_eq β _ hI hJ, covar_eq β _ (continuous_spinBlock _ I) (continuous_spinBlock _ J),
    stateExpect_translate hβ hplus h p hI, stateExpect_translate hβ hplus h p hJ,
    stateExpect_translate hβ hplus h p hIJ]
  rfl

/-- The exchange of two coordinates keeps the means of products of spins. -/
theorem stateExpect_spinBlock_swap (h : ℝ) (z : ι → Site) (I : Finset ι) (i : Fin 3) :
    stateExpect β (constField h) (spinBlock (fun a k => z a (Equiv.swap 0 i k)) I)
      = stateExpect β (constField h) (spinBlock z I) := by
  let φ : Site ≃ Site := Equiv.arrowCongr (Equiv.swap 0 i) (Equiv.refl ℤ)
  have happ : ∀ x k, φ x k = x (Equiv.swap 0 i k) := fun x k => rfl
  have hφ : ∀ u v, Adjacent (φ u) (φ v) ↔ Adjacent u v := fun u v => by
    simp only [Adjacent, happ]
    rw [Equiv.sum_comp (Equiv.swap 0 i) fun k => |u k - v k|]
  exact stateExpect_map hβ hplus φ hφ (constField h) (continuous_spinBlock z I)

end State

/-! ### Weights -/

theorem norm_comp_perm (e : Equiv.Perm (Fin 3)) (x : Site) : ‖fun k => x (e k)‖ = ‖x‖ := by
  have h : ∀ (e : Equiv.Perm (Fin 3)) (x : Site), ‖fun k => x (e k)‖ ≤ ‖x‖ := fun e x =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun k => norm_le_pi_norm x (e k)
  refine le_antisymm (h e x) ?_
  have h1 := h e.symm fun k => x (e k)
  simpa only [Equiv.apply_symm_apply] using h1

theorem pairWeight_congr {R : ℝ} {x y : Site} (h : ‖x‖ = ‖y‖) : pairWeight R x = pairWeight R y := by
  rw [pairWeight, pairWeight, h]

theorem pairingWeight_congr {R : ℝ} {y z : ι → Site} (h : ∀ a b, ‖y a - y b‖ = ‖z a - z b‖)
    (I : Finset ι) : pairingWeight R y I = pairingWeight R z I := by
  have h1 : (fun a b => pairWeight R (y a - y b)) = fun a b => pairWeight R (z a - z b) := by
    funext a b; exact pairWeight_congr (h a b)
  rw [pairingWeight, pairingWeight, h1]

theorem pairingWeight_nonneg {R : ℝ} (hR : 0 ≤ R) (z : ι → Site) (I : Finset ι) :
    0 ≤ pairingWeight R z I :=
  pairingSum_nonneg (fun _ _ => zero_le_one.trans (one_le_pairWeight hR _)) (fun _ => zero_le_one) I

/-- The weight of a pair at distance at least `R / 4`. -/
theorem pairWeight_le_of_far {R : ℝ} (hR : 0 < R) {x : Site} (hx : R / 4 ≤ ‖x‖) :
    pairWeight R x ≤ 17 := by
  have h1 : (1 / 4 : ℝ) ≤ (‖x‖ + 1) / R := by
    rw [le_div_iff₀ hR]; linarith
  have h2 : ((‖x‖ + 1) / R) ^ (-(3 / 2) : ℝ) ≤ (1 / 4 : ℝ) ^ (-(3 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by norm_num)
  have h3 : (1 / 4 : ℝ) ^ (-(3 / 2) : ℝ) ≤ (1 / 4 : ℝ) ^ (-(2 : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  have h4 : (1 / 4 : ℝ) ^ (-(2 : ℕ) : ℝ) = 16 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
  rw [pairWeight]
  linarith

/-! ### The reflected moment of a group -/

/-- **The reflected moment of a group.**  If the first coordinates of the sites of a group are at least
`R / 8`, then the scaled moment of the group together with its mirror image is at most a constant times
the square of the pairing weight of the group. -/
theorem exists_double_bound {Δ : ℝ} (hin : CriticalInputs Δ) {t : ℝ} (ht : 0 < t) (ι : Type)
    [Fintype ι] [LinearOrder ι] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ (y : ι → Site) (I : Finset ι),
      (∀ a ∈ I, R / 8 ≤ (y a 0 : ℝ)) →
        bScale criticalScale R ^ (2 * I.card) * stateExpect criticalCoupling
            (constField (t / criticalScale R))
            (fun σ => spinBlock (fun a => mirror (y a)) I σ * spinBlock y I σ)
          ≤ C * pairingWeight R y I ^ 2 := by
  obtain ⟨C₁, hC₁, hmom⟩ := exists_moment_bound hin ht
  set N := Fintype.card ι with hN
  refine ⟨C₁ ^ (2 * N) * ((Fintype.card (ι ⊕ₗ ι)).factorial * (17 ^ N * 17 ^ N)), by positivity,
    fun R hR y I hy => ?_⟩
  have hR0 : 0 < R := by linarith
  -- the doubled list
  let z : ι ⊕ₗ ι → Site := fun x => Sum.elim (fun a => mirror (y a)) y (ofLex x)
  let e₁ : ι ↪o ι ⊕ₗ ι := OrderEmbedding.ofStrictMono (fun a => toLex (Sum.inl a))
    Sum.Lex.inl_strictMono
  let e₂ : ι ↪o ι ⊕ₗ ι := OrderEmbedding.ofStrictMono (fun a => toLex (Sum.inr a))
    Sum.Lex.inr_strictMono
  have hz₁ : ∀ a, z (e₁ a) = mirror (y a) := fun a => rfl
  have hz₂ : ∀ a, z (e₂ a) = y a := fun a => rfl
  have hne : ∀ j k, e₁ j ≠ e₂ k := fun j k h => by
    have h1 : (Sum.inl j : ι ⊕ ι) = Sum.inr k := toLex.injective h
    exact Sum.inl_ne_inr h1
  have hdisj : Disjoint (I.map e₁.toEmbedding) (I.map e₂.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hu'
    exact hne j k hk.symm
  have hcard : (I.map e₁.toEmbedding ∪ I.map e₂.toEmbedding).card = 2 * I.card := by
    rw [card_union_of_disjoint hdisj, card_map, card_map, two_mul]
  have hprod : ∀ σ : Site → Bool, ∏ u ∈ I.map e₁.toEmbedding ∪ I.map e₂.toEmbedding, spin (σ (z u))
      = spinBlock (fun a => mirror (y a)) I σ * spinBlock y I σ := fun σ => by
    rw [prod_union hdisj, prod_map, prod_map]
    rfl
  have h1 := (hmom R t hR ht.le le_rfl (ι ⊕ₗ ι) z (I.map e₁.toEmbedding ∪ I.map e₂.toEmbedding)).2
  simp only [hprod, hcard] at h1
  refine le_trans h1 ?_
  -- pairs across the plane
  have hfar : ∀ j ∈ I, ∀ k ∈ I, R / 4 ≤ ‖mirror (y j) - y k‖ := fun j hj k hk => by
    refine le_trans ?_ (norm_site_ge _)
    have h2 : (mirror (y j) - y k) 0 = -(y j 0) - y k 0 := by simp [mirror]
    rw [h2]
    push_cast
    have h3 := hy j hj
    have h4 := hy k hk
    refine le_trans ?_ (neg_le_abs _)
    linarith
  have hP : ∀ u v, 0 ≤ pairWeight R (z u - z v) := fun u v =>
    zero_le_one.trans (one_le_pairWeight hR0.le _)
  have h2 := pairingSum_le_mul e₁ e₂ hP (A := 17) (by norm_num) I I hne
    (fun j hj k hk => pairWeight_le_of_far hR0 (hfar j hj k hk))
    (fun j hj k hk => pairWeight_le_of_far hR0 (by rw [norm_sub_rev]; exact hfar j hj k hk))
  have h3 : pairingSum (fun j k => pairWeight R (z (e₁ j) - z (e₁ k))) (fun _ => 1) I
      = pairingWeight R y I :=
    pairingWeight_congr (y := fun a => mirror (y a)) (fun a b => by
      rw [mirror_sub, norm_mirror]) I
  have h4 : pairingSum (fun j k => pairWeight R (z (e₂ j) - z (e₂ k))) (fun _ => 1) I
      = pairingWeight R y I := rfl
  rw [h3, h4] at h2
  have hW := pairingWeight_nonneg hR0.le y I
  have hIN : I.card ≤ N := card_le_univ I
  have h5 : (17 : ℝ) ^ I.card ≤ 17 ^ N := pow_le_pow_right₀ (by norm_num) hIN
  have h6 : C₁ ^ (2 * I.card) ≤ C₁ ^ (2 * N) := pow_le_pow_right₀ hC₁ (by omega)
  calc C₁ ^ (2 * I.card) * pairingWeight R z (I.map e₁.toEmbedding ∪ I.map e₂.toEmbedding)
      ≤ C₁ ^ (2 * N) * ((Fintype.card (ι ⊕ₗ ι)).factorial * (17 ^ N * 17 ^ N)
          * (pairingWeight R y I * pairingWeight R y I)) := by
        refine mul_le_mul h6 (h2.trans ?_) (pairingWeight_nonneg hR0.le _ _) (by positivity)
        gcongr
    _ = _ := by ring

/-! ### The decay -/

/-- The decay for a gap in the first coordinate. -/
theorem exists_cluster_axis {Δ : ℝ} (hin : CriticalInputs Δ) {t : ℝ} (ht : 0 < t) (ι : Type)
    [Fintype ι] [LinearOrder ι] :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ (z : ι → Site) (I J : Finset ι)
      (s : ℤ) (D : ℕ), R ≤ D → (∀ a ∈ I, z a 0 ≤ s) → (∀ b ∈ J, s + D ≤ z b 0) →
        bScale criticalScale R ^ (I.card + J.card)
            * |covar criticalCoupling (constField (t / criticalScale R)) (spinBlock z I)
                (spinBlock z J)|
          ≤ C * Real.exp (-(c * D / R)) * (pairingWeight R z I * pairingWeight R z J) := by
  have hβ := criticalCoupling_nonneg
  obtain ⟨hplus, -⟩ := hin.basic
  obtain ⟨c₀, C₀, R₁, hc₀, -, hmass⟩ :=
    axis_mass hin (pair_bounds hin (pair_decay hin)) t t ht le_rfl
  obtain ⟨C₂, hC₂, hdouble⟩ := exists_double_bound hin ht ι
  refine ⟨c₀ / 2, C₂ * Real.exp (3 * c₀ / 2), max R₁ 8, by positivity, by positivity,
    (by norm_num : (1 : ℝ) ≤ 8).trans (le_max_right _ _), fun R hR z I J s D hD hI hJ => ?_⟩
  have hR8 : 8 ≤ R := (le_max_right _ _).trans hR
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hs : 0 < criticalScale R := blockScale_pos hβ hR1
  obtain ⟨hlim, hμ, -⟩ := hmass t R (abs_of_pos ht).ge (abs_of_pos ht).le
    ((le_max_left _ _).trans hR)
  set h := t / criticalScale R with hh
  have hh0 : 0 ≤ h := div_nonneg ht.le hs.le
  set μ := latticeMass h with hμdef
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  have hb0 : 0 < bScale criticalScale R := div_pos (by positivity) hs
  set b := bScale criticalScale R with hb
  -- the plane and the positions
  have hD8 : 8 ≤ D := by exact_mod_cast hR8.trans hD
  set d := D / 2 with hd
  set m := d / 2 with hm
  let p : Site := Pi.single 0 (s + d)
  let y₁ : ι → Site := fun a => mirror (z a - p) - axisPoint m
  let y₂ : ι → Site := fun a => z a - p - axisPoint m
  have hp0 : p 0 = s + d := Pi.single_eq_same _ _
  have hy₁0 : ∀ a, y₁ a 0 = s + d - z a 0 - m := fun a => by
    simp only [y₁, Pi.sub_apply, axisPoint_apply_zero, mirror, ite_true, hp0]; ring
  have hy₂0 : ∀ a, y₂ a 0 = z a 0 - s - d - m := fun a => by
    simp only [y₂, Pi.sub_apply, axisPoint_apply_zero, hp0]; ring
  have hy₁ : ∀ a ∈ I, (D : ℤ) ≤ 8 * y₁ a 0 := fun a ha => by
    have h1 := hI a ha
    rw [hy₁0]
    omega
  have hy₂ : ∀ a ∈ J, (D : ℤ) ≤ 8 * y₂ a 0 := fun a ha => by
    have h1 := hJ a ha
    rw [hy₂0]
    omega
  have hreal : ∀ k : ℤ, (D : ℤ) ≤ 8 * k → R / 8 ≤ (k : ℝ) := fun k hk => by
    have h1 : (D : ℝ) ≤ 8 * k := by exact_mod_cast hk
    linarith
  have key := covar_spinBlock_sq_le hβ hplus hh0 hμ0 hlim (y₁ := y₁) (y₂ := y₂) (I := I) (J := J)
    (fun a ha => by have := hy₁ a ha; omega) (fun a ha => by have := hy₂ a ha; omega) m
  have e₁ : (fun a => mirror (y₁ a + axisPoint m)) = fun a => z a - p := by
    funext a
    simp only [y₁, sub_add_cancel, mirror_mirror]
  have e₂ : (fun a => y₂ a + axisPoint m) = fun a => z a - p := by
    funext a
    simp only [y₂, sub_add_cancel]
  rw [e₁, e₂, ← covar_spinBlock_translate hβ hplus h z I J p] at key
  have hW₁ : pairingWeight R y₁ I = pairingWeight R z I := pairingWeight_congr (fun a a' => by
    simp only [y₁]
    rw [sub_sub_sub_cancel_right, mirror_sub, norm_mirror, sub_sub_sub_cancel_right]) I
  have hW₂ : pairingWeight R y₂ J = pairingWeight R z J := pairingWeight_congr (fun a a' => by
    simp only [y₂]
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]) J
  have hE₁ := hdouble R hR1 y₁ I fun a ha => hreal _ (hy₁ a ha)
  have hE₂ := hdouble R hR1 y₂ J fun a ha => hreal _ (hy₂ a ha)
  rw [hW₁] at hE₁
  rw [hW₂] at hE₂
  set E₁ := stateExpect criticalCoupling (constField h)
    (fun σ => spinBlock (fun a => mirror (y₁ a)) I σ * spinBlock y₁ I σ) with hE₁def
  set E₂ := stateExpect criticalCoupling (constField h)
    (fun σ => spinBlock (fun a => mirror (y₂ a)) J σ * spinBlock y₂ J σ) with hE₂def
  set W₁ := pairingWeight R z I with hW₁def
  set W₂ := pairingWeight R z J with hW₂def
  have hW₁0 : 0 ≤ W₁ := pairingWeight_nonneg hR0.le z I
  have hW₂0 : 0 ≤ W₂ := pairingWeight_nonneg hR0.le z J
  have hE₂0 : 0 ≤ E₂ := stateExpect_mirror_nonneg hβ hplus h
    (onRight_spinBlock fun a ha => by have := hy₂ a ha; omega) (continuous_spinBlock y₂ J)
  set K := covar criticalCoupling (constField h) (spinBlock z I) (spinBlock z J) with hK
  set x := Real.exp (-(2 * m * μ)) with hx
  have hx0 : 0 < x := Real.exp_pos _
  -- the bound without the exponent
  have hsq : (b ^ (I.card + J.card) * |K|) ^ 2 ≤ (C₂ * x * (W₁ * W₂)) ^ 2 := by
    calc (b ^ (I.card + J.card) * |K|) ^ 2
        = b ^ (2 * I.card) * b ^ (2 * J.card) * K ^ 2 := by
          rw [mul_pow, sq_abs, ← pow_mul, ← pow_add]
          congr 2
          ring
      _ ≤ b ^ (2 * I.card) * b ^ (2 * J.card) * ((x * E₁) * (x * E₂)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = x ^ 2 * ((b ^ (2 * I.card) * E₁) * (b ^ (2 * J.card) * E₂)) := by ring
      _ ≤ x ^ 2 * ((C₂ * W₁ ^ 2) * (C₂ * W₂ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hE₁ hE₂ ?_ ?_) (sq_nonneg x)
          · exact mul_nonneg (by positivity) hE₂0
          · positivity
      _ = (C₂ * x * (W₁ * W₂)) ^ 2 := by ring
  have hle := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  refine hle.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hW₁0 hW₂0))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₂.le
  rw [hx, ← Real.exp_add, Real.exp_le_exp]
  have hmD : (D : ℝ) - 3 ≤ 4 * m := by
    have h1 : D ≤ 4 * m + 3 := by omega
    have h2 : (D : ℝ) ≤ 4 * m + 3 := by exact_mod_cast h1
    linarith
  have h1 : 2 * (m : ℝ) * (c₀ / R) ≤ 2 * m * μ := mul_le_mul_of_nonneg_left hμ (by positivity)
  have h2 : ((D : ℝ) - 3) / 2 * (c₀ / R) ≤ 2 * m * (c₀ / R) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3 : c₀ / R ≤ c₀ := div_le_self hc₀.le hR1
  have h4 : ((D : ℝ) - 3) / 2 * (c₀ / R) = c₀ / 2 * D / R - 3 / 2 * (c₀ / R) := by ring
  linarith

/-- **Exponential decay of the correlation of two groups.**  In the coordinate `i` the sites of `I` lie
below `s`, and the sites of `J` lie above `s + D`, with `D ≥ R`.  The bound holds for all `R ≥ R₀`. -/
theorem cluster_decay {Δ : ℝ} (hin : CriticalInputs Δ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ (z : Fin n → Site) (i : Fin 3)
      (s : ℤ) (D : ℕ) (I J : Finset (Fin n)), R ≤ D → (∀ a ∈ I, z a i ≤ s) →
        (∀ b ∈ J, s + D ≤ z b i) →
          |scaledMoment R t z (I ∪ J) - scaledMoment R t z I * scaledMoment R t z J|
            ≤ C * Real.exp (-(c * D / R)) * (pairingWeight R z I * pairingWeight R z J) := by
  have hβ := criticalCoupling_nonneg
  obtain ⟨hplus, -⟩ := hin.basic
  obtain ⟨c, C, R₀, hc, hC, hR₀, hmain⟩ := exists_cluster_axis hin ht (Fin n)
  refine ⟨c, C, R₀, hc, hC, hR₀, fun R hR z i s D I J hD hI hJ => ?_⟩
  have hR1 : 1 ≤ R := hR₀.trans hR
  have hs : 0 < criticalScale R := blockScale_pos hβ hR1
  have hb0 : 0 < bScale criticalScale R := div_pos (by positivity) hs
  have hD0 : 0 < D := by
    have : (0 : ℝ) < D := by linarith
    exact_mod_cast this
  have hdisj : Disjoint I J := Finset.disjoint_left.mpr fun a ha ha' => by
    have h1 := hI a ha
    have h2 := hJ a ha'
    omega
  -- the coordinate `i` becomes the first coordinate
  let z' : Fin n → Site := fun a k => z a (Equiv.swap 0 i k)
  have hz' : ∀ a, z' a 0 = z a i := fun a => by simp only [z', Equiv.swap_apply_left]
  have h1 := hmain R hR z' I J s D hD (fun a ha => by rw [hz']; exact hI a ha)
    fun b hb => by rw [hz']; exact hJ b hb
  have hnorm : ∀ a a', ‖z' a - z' a'‖ = ‖z a - z a'‖ := fun a a' =>
    norm_comp_perm (Equiv.swap 0 i) (z a - z a')
  rw [pairingWeight_congr hnorm, pairingWeight_congr hnorm] at h1
  refine le_of_eq_of_le ?_ h1
  set h := t / criticalScale R with hh
  have hunion : ∀ (w : Fin n → Site) (σ : Site → Bool),
      spinBlock w (I ∪ J) σ = spinBlock w I σ * spinBlock w J σ := fun w σ => prod_union hdisj
  have hcov : covar criticalCoupling (constField h) (spinBlock z' I) (spinBlock z' J)
      = stateExpect criticalCoupling (constField h) (spinBlock z (I ∪ J))
        - stateExpect criticalCoupling (constField h) (spinBlock z I)
          * stateExpect criticalCoupling (constField h) (spinBlock z J) := by
    rw [covar_eq _ _ (continuous_spinBlock z' I) (continuous_spinBlock z' J),
      ← stateExpect_spinBlock_swap hβ hplus h z (I ∪ J) i,
      ← stateExpect_spinBlock_swap hβ hplus h z I i, ← stateExpect_spinBlock_swap hβ hplus h z J i]
    congr 2
    funext σ
    exact (hunion z' σ).symm
  have hmom : ∀ B, scaledMoment R t z B = bScale criticalScale R ^ B.card
      * stateExpect criticalCoupling (constField h) (spinBlock z B) := fun B => rfl
  rw [hcov, hmom, hmom, hmom, card_union_of_disjoint hdisj, pow_add,
    ← abs_of_pos (mul_pos (pow_pos hb0 I.card) (pow_pos hb0 J.card)), ← abs_mul]
  rw [abs_of_pos (mul_pos (pow_pos hb0 I.card) (pow_pos hb0 J.card))]
  congr 1
  ring

end IsingMag

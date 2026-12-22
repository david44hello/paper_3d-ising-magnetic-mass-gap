-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Decay
public import IsingMag.Lattice.LatticeLaw
public import IsingMag.Lattice.AssignmentEvents
public import IsingMag.Lattice.CylinderEvents

/-!
# Uniform mixing in a weak field

At the magnetic scale `N` there is `L` of order `N` such that events on a set in a cube of radius
`a ≤ L` and events at distance of order `k L` are independent up to the factor
`exp (± C √(A_L / A_a) q 2 ^ (-k))`.  The second set may be infinite.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β ε K : ℝ}

/-- The factor for the second set: `1`, or `√(A_L / A_b)` if the set lies in a cube of radius
`b ≤ L`. -/
def IsExteriorFactor (β : ℝ) (U : Set Site) (L : ℕ) (q : ℝ) : Prop :=
  q = 1 ∨ ∃ (y : Site) (b : ℕ), 1 ≤ b ∧ b ≤ L ∧ (∀ u ∈ U, dist u y ≤ b) ∧
    q = √(avg β L / avg β b)

theorem IsExteriorFactor.mono {U U' : Set Site} {L : ℕ} {q : ℝ} (h : IsExteriorFactor β U L q)
    (hU : U' ⊆ U) : IsExteriorFactor β U' L q := by
  rcases h with h | ⟨y, b, hb, hbL, hy, hq⟩
  · exact Or.inl h
  · exact Or.inr ⟨y, b, hb, hbL, fun u hu => hy u (hU hu), hq⟩

theorem IsExteriorFactor.bounds (hA : AvgBounds β ε K) (hβ : 0 ≤ β) {U : Set Site} {L : ℕ} {q : ℝ}
    (h : IsExteriorFactor β U L q) : 0 ≤ q ∧ q ≤ K := by
  have hK1 := hA.one_le
  rcases h with h | ⟨y, b, hb, hbL, -, hq⟩
  · exact ⟨by rw [h]; exact zero_le_one, by rw [h]; exact hK1⟩
  · rw [hq]
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩⟩
    rw [div_le_iff₀ (avg_pos hβ hb)]
    exact (hA.avg_le hβ hb hbL).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (avg_pos hβ hb).le)

theorem logOdds_empty (μ : Measure (Site → Bool)) [IsProbabilityMeasure μ] (D : Finset Site)
    (τ : Site → Bool) : logOdds μ ∅ D τ = 0 := by
  have h1 : assignmentMass μ ∅ τ = 1 := by simp [assignmentMass]
  rw [logOdds, Finset.empty_union, h1, one_mul]
  by_cases h : assignmentMass μ D τ = 0
  · rw [h, div_zero, Real.log_zero]
  · rw [div_self h, Real.log_one]

/-- The odds of a set against a far cube of radius `L`. -/
theorem exists_exterior_odds (hA : AvgBounds β ε K) (hβ : 0 ≤ β)
    (hodds : ConditionalOdds β (avg β)) : ∃ (K₂ : ℕ) (C : ℝ), 30 ≤ K₂ ∧ 0 < C ∧
    ∀ (U : Finset Site) (L : ℕ) (q : ℝ) (z : Site), 1 ≤ L → IsExteriorFactor β U L q →
      (∀ u ∈ U, ((K₂ : ℝ) + 3) * L ≤ dist u z) → OddsBound β U (closedCube z L) (C * q) := by
  obtain ⟨K₁, C₁, h₁⟩ := hodds.exterior
  obtain ⟨n, hn⟩ := exists_nat_ge K₁
  have hK := hA.K_pos hβ
  have hK1 := hA.one_le
  refine ⟨max 30 n, max C₁ 0 * K + 1, le_max_left _ _, by positivity, ?_⟩
  set K₂ := max 30 n with hK₂
  intro U L q z hL hq hU Λ D' g τ hD' hUΛ hDΛ
  have hq0 := (hq.bounds hA hβ).1
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hK₁ : K₁ ≤ K₂ := hn.trans (by exact_mod_cast le_max_right _ _)
  have hAL := avg_pos hβ hL
  have hDz : ∀ y ∈ D', dist y z ≤ L := fun y hy => mem_closedCube.mp (hD' hy)
  have hK₂0 : (0 : ℝ) ≤ K₂ := Nat.cast_nonneg _
  have hK₂30 : (30 : ℝ) ≤ K₂ := by exact_mod_cast le_max_left 30 n
  have hLL : L ≤ (K₂ + 1) * L := Nat.le_mul_of_pos_left L (by omega)
  have hUz : ∀ u ∈ U, (((K₂ + 1) * L : ℕ) : ℝ) ≤ dist u z := fun u hu => by
    have := hU u hu
    push_cast
    nlinarith
  have hdisj : Disjoint U D' := (disjoint_of_dist (x := z) hDz hUz (by push_cast; nlinarith)).symm
  have hlarge := hA.avg_le hβ hL hLL
  rcases hq with hq | ⟨y, b, hb, hbL, hy, hq⟩
  · have hbound := h₁ Λ D' U g τ hDΛ hUΛ hdisj.symm z L ((K₂ + 1) * L) hL
      (by push_cast; nlinarith) hDz hUz
    rw [logOdds_comm] at hbound
    have h2 : √(avg β ((K₂ + 1) * L) / avg β L) ≤ K := by
      refine Real.sqrt_le_iff.mpr ⟨hK.le, ?_⟩
      rw [div_le_iff₀ hAL]
      exact hlarge.trans (mul_le_mul_of_nonneg_right (by nlinarith) hAL.le)
    rw [hq, mul_one]
    calc _ ≤ _ := hbound
      _ ≤ max C₁ 0 * √(avg β ((K₂ + 1) * L) / avg β L) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ max C₁ 0 * K := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      _ ≤ _ := by linarith
  · rcases U.eq_empty_or_nonempty with hempty | ⟨u₀, hu₀⟩
    · rw [hempty, logOdds_empty, abs_zero]; positivity
    · have hAb := avg_pos hβ hb
      have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
      have hbL' : (b : ℝ) ≤ L := by exact_mod_cast hbL
      have hDy : ∀ w ∈ D', (((K₂ + 1) * L : ℕ) : ℝ) ≤ dist w y := fun w hw => by
        have h1 := hU u₀ hu₀
        have h2 := hy u₀ (mem_coe.mpr hu₀)
        have h3 := hDz w hw
        have h4 := dist_triangle4 u₀ y w z
        rw [dist_comm y w] at h4
        push_cast
        nlinarith
      have hbound := h₁ Λ U D' g τ hUΛ hDΛ hdisj y b ((K₂ + 1) * L) hb (by
        push_cast
        calc K₁ * b ≤ K₂ * b := mul_le_mul_of_nonneg_right hK₁ hb0.le
          _ ≤ K₂ * L := mul_le_mul_of_nonneg_left hbL' hK₂0
          _ < _ := by nlinarith) (fun u hu => hy u (mem_coe.mpr hu)) hDy
      have h2 : √(avg β ((K₂ + 1) * L) / avg β b) ≤ K * q := by
        rw [hq]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc']
        refine div_le_div_of_nonneg_right (hlarge.trans ?_) hAb.le
        exact mul_le_mul_of_nonneg_right (by nlinarith) hAL.le
      calc _ ≤ _ := hbound
        _ ≤ max C₁ 0 * √(avg β ((K₂ + 1) * L) / avg β b) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
        _ ≤ max C₁ 0 * (K * q) := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
        _ ≤ _ := by nlinarith

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (hA : AvgBounds β ε K)

theorem measurableSet_agree (S : Finset Site) (e : Bool) :
    MeasurableSet {σ : Site → Bool | ∀ x ∈ S, σ x = e} := by
  have : {σ : Site → Bool | ∀ x ∈ S, σ x = e} = ⋂ x ∈ S, (fun σ : Site → Bool => σ x) ⁻¹' {e} := by
    ext σ; simp
  rw [this]
  exact S.measurableSet_biInter fun x _ => measurable_pi_apply x (measurableSet_singleton e)

theorem agreeOn_eq_indicator (S : Finset Site) (e : Bool) :
    (agreeOn (S : Set Site) fun _ => e)
      = {σ : Site → Bool | ∀ x ∈ S, σ x = e}.indicator fun _ => (1 : ℝ) := by
  funext σ
  by_cases h : ∀ x ∈ (S : Set Site), σ x = e
  · rw [agreeOn_of_agree h, Set.indicator_of_mem (show σ ∈ {σ | ∀ x ∈ S, σ x = e} from h)]
  · rw [agreeOn_of_not h, Set.indicator_of_notMem (show σ ∉ {σ | ∀ x ∈ S, σ x = e} from h)]

theorem stateExpect_agreeOn_eq (g : Site → ℝ) (S : Finset Site) (e : Bool) :
    stateExpect β g (agreeOn S fun _ => e)
      = (fieldState β g : Measure (Site → Bool)).real {σ | ∀ x ∈ S, σ x = e} := by
  rw [stateExpect, agreeOn_eq_indicator, integral_indicator_const _ (measurableSet_agree S e),
    smul_eq_mul, mul_one]

theorem stateExpect_agreeOn_mul (g : Site → ℝ) (S T : Finset Site) (e e' : Bool) :
    stateExpect β g (fun σ => agreeOn S (fun _ => e) σ * agreeOn T (fun _ => e') σ)
      = (fieldState β g : Measure (Site → Bool)).real
          ({σ | ∀ x ∈ S, σ x = e} ∩ {σ | ∀ x ∈ T, σ x = e'}) := by
  have : (fun σ => agreeOn (S : Set Site) (fun _ => e) σ * agreeOn (T : Set Site) (fun _ => e') σ)
      = ({σ | ∀ x ∈ S, σ x = e} ∩ {σ | ∀ x ∈ T, σ x = e'}).indicator fun _ => (1 : ℝ) := by
    rw [agreeOn_eq_indicator, agreeOn_eq_indicator]
    funext σ
    simp only [Set.indicator_apply, Set.mem_inter_iff]
    by_cases h1 : σ ∈ {σ : Site → Bool | ∀ x ∈ S, σ x = e}
    · by_cases h2 : σ ∈ {σ : Site → Bool | ∀ x ∈ T, σ x = e'}
      · rw [if_pos h1, if_pos h2, if_pos (And.intro h1 h2), one_mul]
      · rw [if_neg h2, if_neg (fun h => h2 (And.right h)), mul_zero]
    · rw [if_neg h1, if_neg (fun h => h1 (And.left h)), zero_mul]
  rw [stateExpect, this, integral_indicator_const _ ((measurableSet_agree S e).inter
    (measurableSet_agree T e')), smul_eq_mul, mul_one]

include hβ hplus hA

/-- **Constant assignments.**  The correlation of two constant assignments decays by a factor two
over every distance `24 L`. -/
theorem exists_const_mixing (hodds : ConditionalOdds β (avg β)) (hosc : OscillationBound β (avg β))
    {Θ : ℝ} (hΘ : 0 < Θ) : ∃ (lam K₂ : ℕ) (C : ℝ), 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ L : ℕ, N ≤ L ∧ L ≤ lam * N ∧ ∀ h : ℝ, WeakField β h N Θ →
        ∀ (x : Site) (a k : ℕ) (V U : Finset Site) (q : ℝ), 1 ≤ a → a ≤ L → V ⊆ closedCube x a →
          IsExteriorFactor β U L q → (∀ u ∈ U, ((K₂ : ℝ) + 24 * (k + 1)) * L ≤ dist u x) →
          ∀ e e' : Bool,
            |(fieldState β (constField h) : Measure (Site → Bool)).real
                ({σ | ∀ x ∈ V, σ x = e} ∩ {σ | ∀ x ∈ U, σ x = e'})
              - (fieldState β (constField h) : Measure (Site → Bool)).real {σ | ∀ x ∈ V, σ x = e}
                * (fieldState β (constField h) : Measure (Site → Bool)).real
                  {σ | ∀ x ∈ U, σ x = e'}|
            ≤ C * √(avg β L / avg β a) * q * (1 / 2) ^ k
              * ((fieldState β (constField h) : Measure (Site → Bool)).real {σ | ∀ x ∈ V, σ x = e}
                * (fieldState β (constField h) : Measure (Site → Bool)).real
                  {σ | ∀ x ∈ U, σ x = e'}) := by
  have hK := hA.K_pos hβ
  obtain ⟨K₀, C₀, c, -, -, hc, -, hfar⟩ := exists_odds_bounds hA hβ hodds
  obtain ⟨K₂, C₁, hK₂, hC₁, hext⟩ := exists_exterior_odds hA hβ hodds
  set Cs := 96 ^ 3 * (2 * (Real.exp c * (Real.exp c - 1))) with hCs
  have hCs0 : 0 ≤ Cs := by
    have : 0 ≤ Real.exp c - 1 := by linarith [Real.add_one_le_exp c]
    positivity
  set η : ℝ := 1 / (2 * (Cs + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηC : η * Cs ≤ 1 / 2 := by
    rw [hη, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  obtain ⟨lam, hlam⟩ := exists_contraction hβ hplus hA hodds hosc hΘ hη0
  refine ⟨lam, K₂ + 3, 2 * Real.exp (C₁ * K) * Real.exp (C₁ * K) * C₁, by positivity,
    fun N hN => ?_⟩
  obtain ⟨L, hNL, hLlam, hcontr⟩ := hlam N hN
  refine ⟨L, hNL, hLlam, fun h hw x a k V U q ha haL hV hq hU e e' => ?_⟩
  have hL : 1 ≤ L := hN.trans hNL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨hq0, hqK⟩ := hq.bounds hA hβ
  set P := (fieldState β (constField h) : Measure (Site → Bool)) with hP
  set mU := stateExpect β (constField h) (agreeOn U fun _ => e') with hmU
  set mV := stateExpect β (constField h) (agreeOn V fun _ => e) with hmV
  have hmU0 : 0 ≤ mU := by rw [hmU, stateExpect_agreeOn_eq]; exact measureReal_nonneg
  have hmV0 : 0 ≤ mV := by rw [hmV, stateExpect_agreeOn_eq]; exact measureReal_nonneg
  -- the ranges on the far cubes
  set Y : ℝ := 2 * Real.exp (C₁ * K) * Real.exp (C₁ * K) * C₁ * q * mU with hY
  have hY0 : 0 ≤ Y := by positivity
  have hK₂' : (30 : ℝ) ≤ K₂ := by exact_mod_cast hK₂
  have hbase : ∀ z, (∀ u ∈ U, ((K₂ : ℝ) + 3) * L ≤ dist u z) →
      stateRange β (constField h) (closedCube z L) (signedAgree U e') ≤ Y := by
    intro z hz
    have hdisj : Disjoint U (closedCube z L) := by
      refine (disjoint_of_dist (x := z) (a := L) (fun y hy => mem_closedCube.mp hy) hz ?_).symm
      nlinarith
    refine (stateRange_signedAgree_le hβ hplus (constField h) hdisj
      (hext U L q z hL hq hz) e').trans ?_
    set b := C₁ * q with hb
    have hb0 : 0 ≤ b := by positivity
    have hbK : Real.exp b ≤ Real.exp (C₁ * K) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hqK hC₁.le)
    have h1 : Real.exp b - 1 ≤ b * Real.exp b := by
      have h2 := Real.add_one_le_exp (-b)
      have h3 : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos b]
    have h0 : 0 ≤ Real.exp b - 1 := by linarith [Real.add_one_le_exp b]
    calc 2 * (Real.exp b * (Real.exp b - 1)) * mU
        ≤ 2 * (Real.exp (C₁ * K) * (b * Real.exp (C₁ * K))) * mU := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ two_pos.le) hmU0
          exact mul_le_mul hbK (h1.trans (mul_le_mul_of_nonneg_left hbK hb0)) h0 (Real.exp_pos _).le
      _ = Y := by rw [hY, hb]; ring
  have hdecay := stateRange_decay hβ hplus hc hfar hL hη0.le hηC (hcontr h hw)
    (signedAgree_mono U e') (dependsOn_signedAgree U e') (ρ := ((K₂ : ℝ) + 3) * L)
    (by nlinarith) hY0 hbase k (x := x)
    (fun u hu => le_trans (le_of_eq (by push_cast; ring)) (hU u hu)) ha haL hV
  have hcorr := abs_mean_agree_sub_le hβ hplus (constField h) V e
    (isLocal_of_dependsOn (dependsOn_signedAgree U e')).continuous (signedAgree_mono U e')
  have e1 : stateExpect β (constField h) (fun σ => agreeOn V (fun _ => e) σ * signedAgree U e' σ)
      = (if e' then 1 else -1) * stateExpect β (constField h)
          (fun σ => agreeOn V (fun _ => e) σ * agreeOn U (fun _ => e') σ) := by
    rw [stateExpect, stateExpect, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun σ => by simp only [signedAgree]; ring)
  have e2 : stateExpect β (constField h) (signedAgree U e') = (if e' then 1 else -1) * mU := by
    rw [hmU, stateExpect, stateExpect, ← integral_const_mul]
    rfl
  have e3 : |(if e' then (1 : ℝ) else -1)| = 1 := by cases e' <;> simp
  rw [e1, e2, ← hmV, mul_left_comm mV, ← mul_sub, abs_mul, e3, one_mul, stateExpect_agreeOn_mul]
    at hcorr
  rw [← stateExpect_agreeOn_eq, ← stateExpect_agreeOn_eq, ← hmV, ← hmU]
  refine hcorr.trans ?_
  refine (mul_le_mul_of_nonneg_right hdecay hmV0).trans ?_
  have hs := Real.sqrt_nonneg (avg β L / avg β a)
  have hpow : ((1 : ℝ) / 2) ^ (k + 1) ≤ (1 / 2) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) k.le_succ
  calc √(avg β L / avg β a) * ((1 / 2) ^ (k + 1) * Y) * mV
      ≤ √(avg β L / avg β a) * ((1 / 2) ^ k * Y) * mV := by gcongr
    _ = _ := by rw [hY]; ring

/-- **All events, with an infinite second set.** -/
theorem exists_event_mixing (hodds : ConditionalOdds β (avg β)) (hosc : OscillationBound β (avg β))
    {Θ : ℝ} (hΘ : 0 < Θ) : ∃ (lam K₂ : ℕ) (C : ℝ), 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ L : ℕ, N ≤ L ∧ L ≤ lam * N ∧ ∀ h : ℝ, WeakField β h N Θ →
        ∀ (x : Site) (a k : ℕ) (V U : Set Site) (q : ℝ) (E F : Set (Site → Bool)), 1 ≤ a → a ≤ L →
          (∀ v ∈ V, dist v x ≤ a) → IsExteriorFactor β U L q →
          (∀ u ∈ U, ((K₂ : ℝ) + 24 * (k + 1)) * L ≤ dist u x) →
          MeasurableSet[cylinderEvents V] E → MeasurableSet[cylinderEvents U] F →
          ∀ θ : ℝ, C * √(avg β L / avg β a) * q * (1 / 2) ^ k ≤ θ → θ ≤ 1 / 2 →
            Real.exp (-(12 * θ))
                * ((fieldState β (constField h) : Measure (Site → Bool)).real E
                  * (fieldState β (constField h) : Measure (Site → Bool)).real F)
              ≤ (fieldState β (constField h) : Measure (Site → Bool)).real (E ∩ F) ∧
            (fieldState β (constField h) : Measure (Site → Bool)).real (E ∩ F)
              ≤ Real.exp (12 * θ)
                * ((fieldState β (constField h) : Measure (Site → Bool)).real E
                  * (fieldState β (constField h) : Measure (Site → Bool)).real F) := by
  classical
  obtain ⟨lam, K₂, C, hC, hmix⟩ := exists_const_mixing hβ hplus hA hodds hosc hΘ
  refine ⟨lam, K₂, C, hC, fun N hN => ?_⟩
  obtain ⟨L, hNL, hLlam, hL⟩ := hmix N hN
  refine ⟨L, hNL, hLlam, fun h hw x a k V U q E F ha haL hV hq hU hE hF θ hθ hθ2 => ?_⟩
  set P := (fieldState β (constField h) : Measure (Site → Bool)) with hP
  have hlaw : IsLatticeLaw P :=
    ⟨fun S τ => state_assignment_pos hβ hplus hodds (constField h) S τ,
      fun S τ τ' => state_assignment_super hβ hplus (constField h) S τ τ'⟩
  have hq0 := (hq.bounds hA hβ).1
  have hθ0 : 0 ≤ θ := le_trans (by positivity) hθ
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hN.trans hNL
  have haL' : (a : ℝ) ≤ L := by exact_mod_cast haL
  -- the first set is finite
  set V₀ : Finset Site := (closedCube x a).filter fun v => v ∈ V with hV₀
  have hVV : (V₀ : Set Site) = V := by
    ext v
    simp only [hV₀, coe_filter, mem_closedCube, Set.mem_setOf_eq]
    exact ⟨fun h => h.2, fun h => ⟨hV v h, h⟩⟩
  have hE' : MeasurableSet[cylinderEvents (V₀ : Set Site)] E := by rw [hVV]; exact hE
  have hfin : ∀ D : Finset Site, (D : Set Site) ⊆ U →
      ∀ F, MeasurableSet[cylinderEvents (D : Set Site)] F →
        Real.exp (-(12 * θ)) * P.real E * P.real F ≤ P.real (E ∩ F) ∧
          P.real (E ∩ F) ≤ Real.exp (12 * θ) * P.real E * P.real F := by
    intro D hD F hF
    have hUD : ∀ u ∈ D, ((K₂ : ℝ) + 24 * (k + 1)) * L ≤ dist u x := fun u hu => hU u (hD hu)
    have hdisj : Disjoint V₀ D := by
      refine disjoint_of_dist (x := x) (a := a) (fun v hv => ?_) hUD ?_
      · exact mem_closedCube.mp (mem_filter.mp hv).1
      · have h1 : (24 : ℝ) * L ≤ ((K₂ : ℝ) + 24 * (k + 1)) * L := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have h2 : (0 : ℝ) ≤ K₂ := Nat.cast_nonneg _
          have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
          linarith
        linarith
    have h1 := event_bounds_of_const hlaw hdisj hθ0 hθ2 (fun e e' => ?_) hE' hF
    · simpa only [mul_assoc] using h1
    · refine (hL h hw x a k V₀ D q ha haL (filter_subset _ _) (hq.mono hD) hUD e e').trans ?_
      exact mul_le_mul_of_nonneg_right hθ (mul_nonneg measureReal_nonneg measureReal_nonneg)
  have hEm : MeasurableSet E := cylinderEvents_le_pi E hE
  have h1 := cylinder_bound P U hEm (by positivity) (by positivity) hfin F hF
  simpa only [mul_assoc] using h1

end State

end IsingMag

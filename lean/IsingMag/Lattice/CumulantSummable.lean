-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.ClusterDecay
public import IsingMag.Lattice.CumulantSplit
public import IsingMag.Lattice.TupleGap
public import IsingMag.Lattice.StateMoments
public import IsingMag.Lattice.SpinSumCovariance

/-!
# Summable bounds for the cumulants of the spins

* `exists_pairCov_uniform`: the pair covariance decays exponentially in all directions, uniformly for
  fields in a compact interval of `(0, ∞)`.
* `abs_covar_spinBlock_le`: by positive association the same holds for the covariance of the products
  of the spins of two groups.
* `exists_cumulant_uniform`: so the cumulants decay exponentially in the distance of any two sites.
* `cumulant_summable`: for `h₀ > 0` the cumulants of the spins at `0, z 1, …, z j` are dominated by a
  summable function of `z`, uniformly for the fields near `h₀`.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {Δ : ℝ}

/-- **Uniform decay of the pair covariance** for fields in a compact interval of `(0, ∞)`. -/
theorem exists_pairCov_uniform (hin : CriticalInputs Δ) {h₀ h₁ : ℝ} (hh₀ : 0 < h₀) (hh : h₀ ≤ h₁) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ h : ℝ, h₀ ≤ h → h ≤ h₁ → ∀ x : Site,
      pairCov criticalCoupling h x ≤ A * Real.exp (-(a * ‖x‖)) := by
  have hs : 0 < criticalScale 1 := blockScale_pos criticalCoupling_nonneg le_rfl
  obtain ⟨c, C, hc, hC, hdecay⟩ := pair_decay hin (h₀ * criticalScale 1) (h₁ * criticalScale 1)
    (mul_pos hh₀ hs) (mul_le_mul_of_nonneg_right hh hs.le)
  refine ⟨c, C * |realAverage criticalCorr 1| + Real.exp (c * C), hc, by positivity,
    fun h h1 h2 x => ?_⟩
  have hx0 : 0 < Real.exp (-(c * ‖x‖)) := Real.exp_pos _
  have habs := abs_pairCov_le criticalCoupling_nonneg hin.basic.1 h x
  rw [add_mul]
  rcases le_or_gt (C * 1) ‖x‖ with hfar | hnear
  · have hpos : 0 < h * criticalScale 1 := mul_pos (hh₀.trans_le h1) hs
    have h3 := hdecay (h * criticalScale 1) 1
      (by rw [abs_of_pos hpos]; exact mul_le_mul_of_nonneg_right h1 hs.le)
      (by rw [abs_of_pos hpos]; exact mul_le_mul_of_nonneg_right h2 hs.le) le_rfl x hfar
    rw [mul_div_cancel_right₀ _ hs.ne', div_one] at h3
    have h4 : C * realAverage criticalCorr 1 * Real.exp (-(c * ‖x‖))
        ≤ C * |realAverage criticalCorr 1| * Real.exp (-(c * ‖x‖)) := by
      have := le_abs_self (realAverage criticalCorr 1)
      gcongr
    have h5 : 0 ≤ Real.exp (c * C) * Real.exp (-(c * ‖x‖)) := by positivity
    exact (le_abs_self _).trans (h3.trans (by linarith))
  · have h3 : 1 ≤ Real.exp (c * C) * Real.exp (-(c * ‖x‖)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h4 : c * ‖x‖ ≤ c * C := mul_le_mul_of_nonneg_left (by linarith) hc.le
      linarith
    have h5 : 0 ≤ C * |realAverage criticalCorr 1| * Real.exp (-(c * ‖x‖)) := by positivity
    linarith [le_abs_self (pairCov criticalCoupling h x)]

/-- The covariance of the products of the spins of two groups with mutual distances at least `D`. -/
theorem abs_covar_spinBlock_le {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    {h a A D : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hK : ∀ x : Site, pairCov β h x ≤ A * Real.exp (-(a * ‖x‖))) {n : ℕ} (y : Fin n → Site)
    (I J : Finset (Fin n)) (hfar : ∀ i ∈ I, ∀ j ∈ J, D ≤ ‖y j - y i‖) :
    |covar β (constField h) (spinBlock y I) (spinBlock y J)|
      ≤ (n : ℝ) ^ 2 * A * Real.exp (-(a * D)) := by
  have hcard : ∀ L : Finset (Fin n), ((L.image y).card : ℝ) ≤ n := fun L => by
    have h1 : (L.image y).card ≤ n := card_image_le.trans ((card_le_univ L).trans (by simp))
    exact_mod_cast h1
  have hx0 : 0 ≤ A * Real.exp (-(a * D)) := by positivity
  refine (abs_covar_le_linear hβ hplus _ (dominated_spinBlock y I) (dominated_spinBlock y J)).trans ?_
  rw [covar_linearSum_linearSum hβ hplus]
  have hterm : ∀ u ∈ I.image y, ∀ v ∈ J.image y, (1 : ℝ) * 1 * covar β (constField h)
      (fun σ => spin (σ 0)) (fun σ => spin (σ (v - u))) ≤ A * Real.exp (-(a * D)) := by
    intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [one_mul, one_mul]
    refine (hK (y j - y i)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hfar i hi j hj) ha)
  calc _ ≤ ∑ _u ∈ I.image y, ∑ _v ∈ J.image y, A * Real.exp (-(a * D)) :=
        Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hterm u hu v hv
    _ = (I.image y).card * ((J.image y).card * (A * Real.exp (-(a * D)))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ n * (n * (A * Real.exp (-(a * D)))) := by
        have h1 := hcard I
        have h2 := hcard J
        gcongr
    _ = _ := by ring

/-- **Uniform decay of the cumulants** of `n` spins for fields in a compact interval of `(0, ∞)`. -/
theorem exists_cumulant_uniform (hin : CriticalInputs Δ) {h₀ h₁ : ℝ} (hh₀ : 0 < h₀) (hh : h₀ ≤ h₁)
    (n : ℕ) : ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ h : ℝ, h₀ ≤ h → h ≤ h₁ → ∀ (y : Fin n → Site)
      (i j : Fin n), |jointCumulant (criticalState h : Measure (Site → Bool))
        fun (l : Fin n) (σ : Site → Bool) => spin (σ (y l))| ≤ A * Real.exp (-(a * ‖y i - y j‖)) := by
  have hβ := criticalCoupling_nonneg
  have hplus := hin.basic.1
  obtain ⟨a, A, ha, hA, hK⟩ := exists_pairCov_uniform hin hh₀ hh
  set c₀ := cumulantConst (Finset.univ : Finset (Fin n)) with hc₀
  have hc₀0 : 0 ≤ c₀ := cumulantConst_nonneg _
  refine ⟨a / (n + 1), (c₀ + 1) * (((n : ℝ) ^ 2 * A + 1) * Real.exp a), by positivity, by positivity,
    fun h h1 h2 y i j => ?_⟩
  set m : Finset (Fin n) → ℝ := fun B => stateExpect criticalCoupling (constField h) (spinBlock y B)
    with hm
  have hcum : (jointCumulant (criticalState h : Measure (Site → Bool))
      fun (l : Fin n) (σ : Site → Bool) => spin (σ (y l))) = cumulantOf m Finset.univ := rfl
  rw [hcum]
  have hm1 : ∀ B, |m B| ≤ 1 := fun B => by
    have h3 := norm_integral_le_of_norm_le_const (μ := (criticalState h : Measure (Site → Bool)))
      (f := spinBlock y B) (C := 1)
      (Eventually.of_forall fun σ => by rw [Real.norm_eq_abs, abs_spinBlock])
    rw [probReal_univ, mul_one] at h3
    exact h3
  obtain ⟨k, s, D, p, q, hD, hgap, hp, hq⟩ := exists_gap y i j
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- the exponent
  have hexp : Real.exp (-(a * D)) ≤ Real.exp a * Real.exp (-(a / (n + 1) * ‖y i - y j‖)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h3 : ‖y i - y j‖ ≤ (n + 1) * ((D : ℝ) + 1) :=
      hD.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have h4 : a / (n + 1) * ‖y i - y j‖ ≤ a / (n + 1) * ((n + 1) * ((D : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : a / (n + 1) * ((n + 1) * ((D : ℝ) + 1)) = a * (D + 1) := by field_simp
    linarith
  have hx0 : 0 < Real.exp (-(a / (n + 1) * ‖y i - y j‖)) := Real.exp_pos _
  have hone : ∀ π : Finpartition (Finset.univ : Finset (Fin n)), ∏ _B ∈ π.parts, (1 : ℝ) ≤ 1 :=
    fun π => by rw [Finset.prod_const_one]
  have hfinal : ∀ ε : ℝ, ε ≤ ((n : ℝ) ^ 2 * A + 1) * Real.exp (-(a * D)) →
      0 ≤ ε → c₀ * ε ≤ (c₀ + 1) * (((n : ℝ) ^ 2 * A + 1) * Real.exp a)
        * Real.exp (-(a / (n + 1) * ‖y i - y j‖)) := fun ε hε hε0 => by
    calc c₀ * ε ≤ (c₀ + 1) * (((n : ℝ) ^ 2 * A + 1)
          * (Real.exp a * Real.exp (-(a / (n + 1) * ‖y i - y j‖)))) := by
          refine mul_le_mul (by linarith) (hε.trans ?_) hε0 (by linarith)
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  rcases Nat.eq_zero_or_pos D with hD0 | hD0
  · -- no gap: the cumulant is bounded
    have h3 := abs_cumulantOf_le (w := fun _ => 1) (P := 1) (fun B (_ : B ⊆ Finset.univ) => hm1 B)
      zero_le_one hone
    refine h3.trans (hfinal 1 ?_ zero_le_one)
    rw [hD0, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have : 0 ≤ (n : ℝ) ^ 2 * A := by positivity
    linarith
  · -- the two sides of the gap
    set I : Finset (Fin n) := Finset.univ.filter fun l => y l k ≤ s with hI
    set J : Finset (Fin n) := Finset.univ.filter fun l => ¬ y l k ≤ s with hJ
    have hIJ : Disjoint I J := Finset.disjoint_filter_filter_not _ _ _
    have hunion : I ∪ J = Finset.univ := Finset.filter_union_filter_not_eq _ _
    have hIne : I.Nonempty := ⟨p, by simp [hI, hp]⟩
    have hJne : J.Nonempty := ⟨q, by simp only [hJ, mem_filter, mem_univ, true_and]; omega⟩
    set ε := (n : ℝ) ^ 2 * A * Real.exp (-(a * D)) with hε
    have hε0 : 0 ≤ ε := by positivity
    have hdiff : ∀ B : Finset (Fin n), B ⊆ Finset.univ →
        |m B - m (B ∩ I) * m (B ∩ J)| ≤ ε * 1 := fun B _ => by
      have hB : B = B ∩ I ∪ B ∩ J := by rw [← inter_union_distrib_left, hunion, inter_univ]
      have hBd : Disjoint (B ∩ I) (B ∩ J) := hIJ.mono inter_subset_right inter_subset_right
      have h3 : m B - m (B ∩ I) * m (B ∩ J)
          = covar criticalCoupling (constField h) (spinBlock y (B ∩ I)) (spinBlock y (B ∩ J)) := by
        rw [covar_eq _ _ (continuous_spinBlock y _) (continuous_spinBlock y _)]
        congr 1
        change stateExpect _ _ (spinBlock y B) = _
        congr 1
        funext σ
        conv_lhs => rw [hB]
        exact Finset.prod_union hBd
      rw [h3, mul_one]
      refine abs_covar_spinBlock_le hβ hplus ha.le hA.le (hK h h1 h2) y _ _ fun i' hi' j' hj' => ?_
      have h4 : y i' k ≤ s := (mem_filter.mp (mem_inter.mp hi').2).2
      have h5 : ¬ y j' k ≤ s := (mem_filter.mp (mem_inter.mp hj').2).2
      have h6 : s + D ≤ y j' k := (hgap j').resolve_left h5
      refine le_trans ?_ (norm_le_pi_norm (y j' - y i') k)
      rw [Int.norm_eq_abs, Pi.sub_apply]
      refine le_trans ?_ (le_abs_self _)
      exact_mod_cast (by omega : (D : ℤ) ≤ y j' k - y i' k)
    have h3 := abs_cumulantOf_le_of_split (m := m) (w := fun _ => 1) (P := 1) hIJ hIne hJne hunion
      (by simp only [hm, stateExpect]; simp [spinBlock]) hε0 (fun B _ => hm1 B)
      (fun B _ => by
        rw [abs_mul]
        exact mul_le_one₀ (hm1 _) (abs_nonneg _) (hm1 _)) hdiff zero_le_one hone
    rw [mul_one] at h3
    refine h3.trans (hfinal ε ?_ hε0)
    rw [hε]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-! ### Sums over the lattice -/

/-- For `a > 0` the function `exp (-a |x|)`, with the maximum norm, is summable over the lattice. -/
theorem summable_exp_norm {a : ℝ} (ha : 0 < a) :
    Summable fun x : Site => Real.exp (-(a * ‖x‖)) := by
  let f : ℤ → ℝ := fun k => Real.exp (-(a / 3 * |(k : ℝ)|))
  have hf0 : ∀ k, 0 ≤ f k := fun k => (Real.exp_pos _).le
  have hnat : Summable fun k : ℕ => Real.exp ((k : ℝ) * -(a / 3)) :=
    Real.summable_exp_nat_mul_iff.mpr (by linarith)
  have hf : Summable f := by
    refine Summable.of_nat_of_neg (hnat.congr fun k => ?_) (hnat.congr fun k => ?_)
    · simp only [f, Int.cast_natCast, Nat.abs_cast]
      congr 1; ring
    · simp only [f, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
      congr 1; ring
  have hprod : ∀ x : Site, Real.exp (-(a * ‖x‖)) ≤ ∏ i, f (x i) := fun x => by
    rw [← Real.exp_sum, Real.exp_le_exp, Fin.sum_univ_three]
    have h1 : ∀ i, |(x i : ℝ)| ≤ ‖x‖ := fun i => by
      rw [← Int.norm_eq_abs]; exact norm_le_pi_norm x i
    have h2 := mul_le_mul_of_nonneg_left (h1 0) (show 0 ≤ a / 3 by linarith)
    have h3 := mul_le_mul_of_nonneg_left (h1 1) (show 0 ≤ a / 3 by linarith)
    have h4 := mul_le_mul_of_nonneg_left (h1 2) (show 0 ≤ a / 3 by linarith)
    linarith
  refine summable_of_sum_le (c := ∏ _i : Fin 3, ∑' k, f k) (fun x => (Real.exp_pos _).le)
    fun T => ?_
  calc ∑ x ∈ T, Real.exp (-(a * ‖x‖)) ≤ ∑ x ∈ T, ∏ i, f (x i) :=
        Finset.sum_le_sum fun x _ => hprod x
    _ ≤ ∑ x ∈ Fintype.piFinset fun i : Fin 3 => T.image fun x => x i, ∏ i, f (x i) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx => Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hx)
          fun x _ _ => Finset.prod_nonneg fun i _ => hf0 _
    _ = ∏ i : Fin 3, ∑ k ∈ T.image fun x => x i, f k := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ _i : Fin 3, ∑' k, f k := Finset.prod_le_prod₀
        (fun i _ => Finset.sum_nonneg fun k _ => hf0 k) fun i _ => hf.sum_le_tsum _ fun k _ => hf0 k

/-- **Summable bounds for the cumulants**, uniformly for the fields near `h₀ > 0`. -/
theorem cumulant_summable (hin : CriticalInputs Δ) :
    ∀ j, 1 ≤ j → ∀ h₀ : ℝ, 0 < h₀ → ∃ U ∈ 𝓝 h₀, ∃ b : (Fin j → Site) → ℝ, Summable b ∧
      ∀ h ∈ U, ∀ z : Fin j → Site, |jointCumulant (criticalState h : Measure (Site → Bool))
        fun i σ => spin (σ ((Fin.cons 0 z : Fin (j + 1) → Site) i))| ≤ b z := by
  intro j hj h₀ hh₀
  obtain ⟨a, A, ha, hA, hcum⟩ := exists_cumulant_uniform hin (h₀ := h₀ / 2) (h₁ := 2 * h₀)
    (by linarith) (by linarith) (j + 1)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  let f : Site → ℝ := fun x => Real.exp (-(a / j * ‖x‖))
  have hf : Summable f := summable_exp_norm (div_pos ha hj0)
  refine ⟨Set.Icc (h₀ / 2) (2 * h₀), Icc_mem_nhds (by linarith) (by linarith),
    fun z => A * ∏ i, |f (z i)|, (summable_prod_abs fun _ => hf).mul_left A, fun h hh z => ?_⟩
  -- the farthest site
  have : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin j)) (fun i => ‖z i‖)
    Finset.univ_nonempty
  have h1 := hcum h hh.1 hh.2 (Fin.cons 0 z) l.succ 0
  rw [Fin.cons_succ, Fin.cons_zero, sub_zero] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hA.le)
  have h2 : ∀ i, |f (z i)| = Real.exp (-(a / j * ‖z i‖)) := fun i => abs_of_pos (Real.exp_pos _)
  simp only [h2]
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_neg_distrib, neg_le_neg_iff]
  calc ∑ i, a / j * ‖z i‖ ≤ ∑ _i : Fin j, a / j * ‖z l‖ :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hl i (Finset.mem_univ i)) (by positivity)
    _ = a * ‖z l‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

end IsingMag

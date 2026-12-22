-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Averages
public import IsingMag.Lattice.GHS
public import IsingMag.Lattice.EquationOfState

/-!
# The response to a constant field, and Lemma 3.1

* `exists_magnetization_le`: the magnetization at the field `t / s_R` is at most a constant times
  `s_R / R³`, uniformly for `t` in a compact interval and `R ≥ 1` (2.3).
* `sum_covar_le`: the sum of the covariances of a spin with any finite set of spins is at most the
  magnetization divided by the field (3.2).
* `exists_oscillation`: Lemma 3.1, the oscillation bound in a constant field.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β Δ : ℝ}

/-- The constant field. -/
abbrev constField (h : ℝ) : Site → ℝ := fun _ => h

/-- The magnetization at the magnetic scale, uniformly on compact intervals and for all `R ≥ 1`. -/
theorem exists_magnetization_le (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplusb : PlusBoundaryBound (stateCorr β) (plusMean β)) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ R t : ℝ, 1 ≤ R → 0 ≤ t → t ≤ t₁ →
      magnetization β (t / blockScale (stateCorr β) R)
        ≤ C * (blockScale (stateCorr β) R / R ^ 3) := by
  have hplus := tendsto_plusMean hβ hmom hplusb
  have hmono := magnetization_mono dingSongSunComparison hβ hplus
  obtain ⟨P, m, μ, M, hM, -, hm, -, hall, -⟩ := equation_of_state_at hβ Δ hmom hplusb
  -- the function of the equation of state is the magnetization
  have hmag : ∀ h, m h = magnetization β h := fun h =>
    tendsto_nhds_unique (hm h (fun _ _ => 0) fun _ _ => by simp)
      (tendsto_magnetization dingSongSunComparison hβ hplus h fun _ _ => 0)
  have hlim : Tendsto (fun R => bScale (blockScale (stateCorr β)) R
      * m (t₁ / blockScale (stateCorr β) R)) atTop (𝓝 (M * t₁ ^ pExp Δ)) := by
    have h := (hall 0).1
    simp only [iteratedDeriv_zero] at h
    exact h.tendsto_at (Set.mem_Ioi.mpr ht₁)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hlim.eventually_lt_const (lt_add_one _))
  have hM0 : 0 ≤ M * t₁ ^ pExp Δ := mul_nonneg hM.le (Real.rpow_nonneg ht₁.le _)
  refine ⟨M * t₁ ^ pExp Δ + 1 + max R₁ 1 ^ 3, by positivity, fun R t hR ht0 ht => ?_⟩
  have hs := blockScale_pos hβ hR
  have hR0 : (0 : ℝ) < R := by linarith
  have h1 : magnetization β (t / blockScale (stateCorr β) R)
      ≤ magnetization β (t₁ / blockScale (stateCorr β) R) :=
    hmono (div_le_div_of_nonneg_right ht hs.le)
  refine h1.trans ?_
  rcases le_or_gt R₁ R with hRR | hRR
  · have h2 := (hR₁ R hRR).le
    rw [hmag, bScale, div_mul_eq_mul_div, div_le_iff₀ hs] at h2
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hs.le)
    have : 0 ≤ max R₁ 1 ^ 3 := by positivity
    linarith
  · have h3 : magnetization β (t₁ / blockScale (stateCorr β) R) ≤ 1 :=
      le_of_tendsto' (tendsto_free_magnetization dingSongSunComparison hβ hplus _) fun n =>
        (abs_le.mp (abs_boxMean_le_one β _ _ _)).2
    have h4 : 1 ≤ blockScale (stateCorr β) R := by
      have h5 := one_le_pairSum hβ hR
      rw [← blockScale_sq hβ hR] at h5
      nlinarith
    have h6 : R ^ 3 ≤ max R₁ 1 ^ 3 := by
      gcongr
      exact hRR.le.trans (le_max_left _ _)
    refine h3.trans ?_
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    nlinarith [mul_nonneg (add_nonneg hM0 zero_le_one) hs.le,
      mul_le_mul h6 h4 zero_le_one (by positivity : (0 : ℝ) ≤ max R₁ 1 ^ 3)]

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

theorem stateExpect_spin (h : ℝ) (x : Site) :
    stateExpect β (constField h) (fun σ => spin (σ x)) = magnetization β h :=
  tendsto_nhds_unique (tendsto_boxExpect_cube hβ hplus (constField h) (continuous_spin_apply x))
    (tendsto_boxMean_const hβ hplus h x)

/-- (3.2): the sum of the covariances of one spin. -/
theorem sum_covar_le {h : ℝ} (hh : 0 < h) (x : Site) (Y : Finset Site) :
    ∑ y ∈ Y, covar β (constField h) (fun σ => spin (σ x)) (fun σ => spin (σ y))
      ≤ magnetization β h / h := by
  have hleft := tendsto_finset_sum Y fun y _ => tendsto_boxCov_cube hβ hplus (constField h)
    (continuous_spin_apply x) (continuous_spin_apply y)
  have hright := (tendsto_boxMean_const hβ hplus h x).div_const h
  refine le_of_tendsto_of_tendsto hleft hright ?_
  obtain ⟨N, hN⟩ := exists_cube_superset (insert x Y)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hx : x ∈ cube n := hN n hn (mem_insert_self x Y)
  have hY : Y ⊆ cube n := fun y hy => hN n hn (mem_insert_of_mem hy)
  have hGHS := GHS.sum_covariance_le (V := cube n) (fun u v => coupling β u v)
    (fun u v => coupling_nonneg hβ _ _) ⟨x, hx⟩ hh
  have hterm : ∀ y (hy : y ∈ cube n), boxCov β (cube n) (constField h) (fun σ => spin (σ x))
      (fun σ => spin (σ y))
      = gibbsMean (fun u v : cube n => coupling β u v) (fun _ => h)
          (fun σ => spin (σ ⟨x, hx⟩) * spin (σ ⟨y, hy⟩))
        - spinMean (fun u v : cube n => coupling β u v) (fun _ => h) ⟨x, hx⟩
          * spinMean (fun u v : cube n => coupling β u v) (fun _ => h) ⟨y, hy⟩ := fun y hy => by
    simp only [boxCov, boxExpect, spinMean, extend, hx, hy, dite_true]
  calc ∑ y ∈ Y, boxCov β (cube n) (constField h) (fun σ => spin (σ x)) (fun σ => spin (σ y))
      ≤ ∑ y ∈ cube n, boxCov β (cube n) (constField h) (fun σ => spin (σ x))
          (fun σ => spin (σ y)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hY fun y _ _ =>
          boxCov_nonneg hβ _ _ (spin_monotone x) (spin_monotone y)
    _ = ∑ y : cube n, (gibbsMean (fun u v : cube n => coupling β u v) (fun _ => h)
            (fun σ => spin (σ ⟨x, hx⟩) * spin (σ y))
          - spinMean (fun u v : cube n => coupling β u v) (fun _ => h) ⟨x, hx⟩
            * spinMean (fun u v : cube n => coupling β u v) (fun _ => h) y) := by
        rw [← Finset.sum_coe_sort (cube n)]
        exact Finset.sum_congr rfl fun y _ => hterm y y.2
    _ ≤ boxMean β (cube n) (fun _ => h) x / h := by
        rw [boxMean_of_mem β _ hx]
        exact hGHS

theorem covar_linearSum_right (g : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : Continuous F)
    (Q : Finset Site) (d : Site → ℝ) :
    covar β g F (linearSum Q d) = ∑ y ∈ Q, d y * covar β g F fun σ => spin (σ y) := by
  have hint : ∀ {G : (Site → Bool) → ℝ}, Continuous G →
      Integrable G (fieldState β g : Measure (Site → Bool)) := fun hG =>
    integrable_of_continuous hG _
  have hlin : Continuous (linearSum Q d) :=
    (isLocal_of_dependsOn (dependsOn_linearSum Q d)).continuous
  rw [covar_eq β g hF hlin]
  have h1 : (fun σ => F σ * linearSum Q d σ) = fun σ => ∑ y ∈ Q, d y * (F σ * spin (σ y)) := by
    funext σ
    rw [linearSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : stateExpect β g (fun σ => F σ * linearSum Q d σ)
      = ∑ y ∈ Q, d y * stateExpect β g fun σ => F σ * spin (σ y) := by
    rw [h1, stateExpect, integral_finset_sum]
    · exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
    · exact fun y _ => (hint (hF.mul (continuous_spin_apply y))).const_mul _
  have h3 : stateExpect β g (linearSum Q d) = ∑ y ∈ Q, d y * stateExpect β g fun σ => spin (σ y) := by
    unfold linearSum
    rw [stateExpect, integral_finset_sum _ fun y _ => (hint (continuous_spin_apply y)).const_mul _]
    exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
  rw [h2, h3, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [covar_eq β g hF (continuous_spin_apply y)]
  ring

theorem covar_comm (g : Site → ℝ) (F G : (Site → Bool) → ℝ) : covar β g F G = covar β g G F :=
  ProbabilityTheory.covariance_comm _ _

/-- The variance of the sum of the spins of a finite set in a constant field. -/
theorem covar_sum_self_le {h : ℝ} (hh : 0 < h) (Q : Finset Site) :
    covar β (constField h) (linearSum Q fun _ => 1) (linearSum Q fun _ => 1)
      ≤ Q.card * (magnetization β h / h) := by
  have hlin : Continuous (linearSum Q fun _ => 1) :=
    (isLocal_of_dependsOn (dependsOn_linearSum Q _)).continuous
  rw [covar_linearSum_right hβ hplus _ hlin, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [one_mul, covar_comm hβ hplus, covar_linearSum_right hβ hplus _ (continuous_spin_apply x)]
  simp only [one_mul]
  exact sum_covar_le hβ hplus hh x Q

/-- **Lemma 3.1.**  Let the plus means tend to `0`, and let `F` be an increasing function of
finitely many spins outside the cube of radius `H d`.  In a constant field `h ≥ 0` its range on a
cube of radius `d` is at most a small multiple of the range on the cube of radius `H d`, plus a
multiple of the covariance with the block spin, as long as the field is weak on the scale `H d`. -/
theorem exists_oscillation {ε K : ℝ} (hA : AvgBounds β ε K) (hosc : OscillationBound β (avg β)) :
    ∃ H : ℕ, 2 ≤ H ∧ ∀ δ : ℝ, 0 < δ → ∃ M κ : ℝ, 0 ≤ M ∧ 0 < κ ∧
      ∀ (z : Site) (d : ℕ), 1 ≤ d → ∀ h : ℝ, 0 ≤ h →
      h ^ 2 * (((H * d : ℕ) : ℝ) ^ 6 * avg β (H * d)) ≤ κ →
      ∀ F : (Site → Bool) → ℝ, IsLocal F → Monotone F →
        DependsOn F ((closedCube z (H * d) : Finset Site) : Set Site)ᶜ →
        stateRange β (constField h) (closedCube z d) F
          ≤ δ * stateRange β (constField h) (closedCube z (H * d)) F
            + M * covar β (constField h) F (blockSpin (closedCube z d) (avg β d)) := by
  classical
  obtain ⟨H, hH, hbound⟩ := hosc
  refine ⟨H, hH, fun δ hδ => ?_⟩
  obtain ⟨M₀, hM₀⟩ := hbound (δ / 2) (by positivity)
  set M := max M₀ 0 with hM
  have hK := hA.K_pos hβ
  have hM0 : 0 ≤ M := le_max_right _ _
  -- the constant of the admissible fields
  set q : ℝ := δ / (2 * (2 + M * √(4 * K))) with hq
  have hden : 0 < 2 * (2 + M * √(4 * K)) := by positivity
  have hq0 : 0 < q := by positivity
  refine ⟨M, q ^ 2 / (216 * K), hM0, by positivity, fun z d hd h hh hsmall F hF hmono hdep => ?_⟩
  set Q := closedCube z (H * d) with hQdef
  set B := closedCube z d with hBdef
  have hHd : 1 ≤ H * d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hBQ : B ⊆ Q := closedCube_mono z (Nat.le_mul_of_pos_left d (by omega))
  -- the field that vanishes on `Q`
  set g₀ : Site → ℝ := fun x => if x ∈ Q then 0 else h with hg₀
  have hraise : raise g₀ Q h = constField h := by
    funext x
    by_cases hx : x ∈ Q
    · simp only [raise, hg₀, if_pos hx, zero_add, mul_one]
    · simp only [raise, hg₀, if_neg hx, mul_zero, add_zero]
  -- the coefficients of the block spin as coefficients on `Q`
  set c : ℝ := (B.card * √(avg β d))⁻¹ with hc
  set e : Site → ℝ := fun x => if x ∈ B then c else 0 with he
  have hc0 : 0 ≤ c := by positivity
  have he0 : ∀ x ∈ Q, 0 ≤ e x := fun x _ => by simp only [he]; split_ifs <;> [exact hc0; exact le_rfl]
  have hZ : blockSpin B (avg β d) = linearSum Q e := by
    rw [hA.blockSpin_eq hβ β]
    funext σ
    unfold linearSum
    rw [← Finset.sum_subset hBQ fun x _ hx => by simp only [he, if_neg hx, zero_mul]]
    exact Finset.sum_congr rfl fun x hx => by simp only [he, if_pos hx, hc]
  have hquadZ : quadForm β Q e ≤ 4 * K := by
    have : quadForm β Q e = quadForm β B fun _ => c := by
      unfold quadForm
      rw [← Finset.sum_subset hBQ fun x _ hx => Finset.sum_eq_zero fun y _ => by
        simp only [he, if_neg hx, zero_mul]]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_subset hBQ fun y _ hy => by simp only [he, if_neg hy, mul_zero, zero_mul]]
      exact Finset.sum_congr rfl fun y hy => by simp only [he, if_pos hx, if_pos hy]
    rw [this]
    exact hA.quadForm_blockSpin_le hβ z hd
  have hquadh : √(quadForm β Q fun _ => h) ≤ q := by
    rw [Real.sqrt_le_left hq0.le, quadForm_const_mul]
    have h1 := hA.quadForm_le hβ z hHd
    calc h ^ 2 * quadForm β Q (fun _ => 1)
        ≤ h ^ 2 * (216 * K * (((H * d : ℕ) : ℝ) ^ 6 * avg β (H * d))) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg h)
      _ = 216 * K * (h ^ 2 * (((H * d : ℕ) : ℝ) ^ 6 * avg β (H * d))) := by ring
      _ ≤ 216 * K * (q ^ 2 / (216 * K)) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = q ^ 2 := by field_simp
  -- the printed bound for the field that vanishes on `Q`, by exhausting its support
  obtain ⟨m, hm⟩ := id hF
  set T : Finset Site := cube m \ Q with hT
  have hdepT : DependsOn F (T : Set Site) := by
    intro σ τ hστ
    -- change `σ` to `τ` first on the cube, then on `Q`
    let ρ : Site → Bool := fun x => if x ∈ Q then σ x else τ x
    have h1 : F σ = F ρ := hm fun x hx => by
      by_cases hxQ : x ∈ Q
      · simp only [ρ, if_pos hxQ]
      · simp only [ρ, if_neg hxQ]; exact hστ x (mem_sdiff.mpr ⟨hx, hxQ⟩)
    have h2 : F ρ = F τ := hdep fun x hx => by
      have hxQ : x ∉ Q := hx
      simp only [ρ, if_neg hxQ]
    exact h1.trans h2
  have hprinted : stateRange β g₀ B F ≤ δ / 2 * stateRange β g₀ Q F
      + M₀ * covar β g₀ F (blockSpin B (avg β d)) := by
    let G : ℕ → Site → ℝ := fun n x => if x ∈ cube n then g₀ x else 0
    have hG : ∀ m, ∀ᶠ n in atTop, ∀ y ∈ cube m, G n y = g₀ y := fun m =>
      (eventually_ge_atTop m).mono fun n hn y hy => if_pos (cube_mono hn hy)
    have hZloc : IsLocal (blockSpin B (avg β d)) := by
      rw [hZ]; exact isLocal_of_dependsOn (dependsOn_linearSum Q e)
    refine le_of_tendsto_of_tendsto' (tendsto_stateRange hβ hplus g₀ hG B hF)
      (((tendsto_stateRange hβ hplus g₀ hG Q hF).const_mul _).add
        ((tendsto_covar hβ hplus g₀ hG hF hZloc).const_mul _)) fun n => ?_
    refine hM₀ z d hd (G n) ?_ (fun x hx => ?_) F hmono ⟨T, hdepT, ?_⟩
    · refine (cube n).finite_toSet.subset fun x hx => ?_
      by_contra hxn
      exact hx (if_neg hxn)
    · have hxQ : x ∈ Q := hx
      simp only [G, hg₀, if_pos hxQ, ite_self]
    · exact Finset.sdiff_disjoint
  -- raise the field on `Q`
  have hself := stateRange_raise_self hβ hplus g₀ Q hF hmono h
  have hr := (abs_le.mp (abs_stateRange_raise_sub_le hβ hplus g₀ hBQ hF hmono hh)).2
  have hcov := (abs_le.mp (abs_covar_raise_sub_le hβ hplus g₀ Q hF hmono hh he0)).1
  rw [hraise] at hself hr hcov
  rw [hZ] at hprinted ⊢
  set D := stateRange β g₀ Q F with hD
  have hD0 : 0 ≤ D := stateRange_nonneg hβ hplus g₀ Q hF.continuous hmono
  have hcov0 : 0 ≤ covar β g₀ F (linearSum Q e) := covar_nonneg hβ hplus g₀ hF.continuous
    (isLocal_of_dependsOn (dependsOn_linearSum Q e)).continuous hmono (linearSum_mono Q he0)
  rw [hself]
  have hsqZ : √(quadForm β Q e) ≤ √(4 * K) := Real.sqrt_le_sqrt hquadZ
  have h1 : √(quadForm β Q fun _ => h) * √(quadForm β Q e) * D ≤ q * √(4 * K) * D :=
    mul_le_mul_of_nonneg_right (mul_le_mul hquadh hsqZ (Real.sqrt_nonneg _) hq0.le) hD0
  have h2 : 2 * √(quadForm β Q fun _ => h) * D ≤ 2 * q * D :=
    mul_le_mul_of_nonneg_right (by linarith) hD0
  have h3 : M₀ * covar β g₀ F (linearSum Q e) ≤ M * covar β g₀ F (linearSum Q e) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hcov0
  have h4 : M * covar β g₀ F (linearSum Q e)
      ≤ M * (covar β (constField h) F (linearSum Q e) + q * √(4 * K) * D) :=
    mul_le_mul_of_nonneg_left (by linarith) hM0
  have h5 : 2 * q * D + M * (q * √(4 * K) * D) = δ / 2 * D := by
    have : q * (2 * (2 + M * √(4 * K))) = δ := div_mul_cancel₀ _ hden.ne'
    linear_combination (D / 2) * this
  nlinarith

end State

end IsingMag

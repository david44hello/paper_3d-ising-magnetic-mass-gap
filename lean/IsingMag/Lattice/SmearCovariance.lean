-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.ReflectionPositive
public import IsingMag.Lattice.Response

/-!
# Covariances of functions of the smeared field on the lattice

* `abs_covar_le_linear`: the covariance of two dominated functions is at most the covariance of
  their linear majorants (FKG with both signs).
* `stateExpect_translate`: the state in a constant field is invariant under translations.
* `dominated_smear`: a Lipschitz function of finitely many smears has a linear majorant.
* `exists_smear_decay`: covariances of Lipschitz functions of smears whose supports are separated by
  the time `u` are at most a constant times `exp (-c u)`, uniformly in `R`.  The rate `c` does not
  depend on the functions.
* `exists_smear_cov_lower`: the covariance of two nonnegative smears stays away from zero.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap NNReal

namespace IsingMag

variable {β : ℝ}

/-! ### Linearity and the majorant -/

theorem covar_add_left (β : ℝ) (g : Site → ℝ) {F G K : (Site → Bool) → ℝ} (hF : Continuous F)
    (hG : Continuous G) (hK : Continuous K) :
    covar β g (fun σ => F σ + G σ) K = covar β g F K + covar β g G K := by
  have h1 : Continuous fun σ => F σ + G σ := by fun_prop
  have h2 : (fun σ => (F σ + G σ) * K σ) = fun σ => F σ * K σ + G σ * K σ := by
    funext σ; ring
  rw [covar_eq β g h1 hK, covar_eq β g hF hK, covar_eq β g hG hK, stateExpect_add β g hF hG, h2,
    stateExpect_add β g (F := fun σ => F σ * K σ) (G := fun σ => G σ * K σ) (hF.mul hK)
      (hG.mul hK)]
  ring

theorem covar_sub_left (β : ℝ) (g : Site → ℝ) {F G K : (Site → Bool) → ℝ} (hF : Continuous F)
    (hG : Continuous G) (hK : Continuous K) :
    covar β g (fun σ => F σ - G σ) K = covar β g F K - covar β g G K := by
  have h1 : Continuous fun σ => F σ - G σ := by fun_prop
  have h2 : (fun σ => (F σ - G σ) * K σ) = fun σ => F σ * K σ - G σ * K σ := by
    funext σ; ring
  rw [covar_eq β g h1 hK, covar_eq β g hF hK, covar_eq β g hG hK, stateExpect_sub β g hF hG, h2,
    stateExpect_sub β g (F := fun σ => F σ * K σ) (G := fun σ => G σ * K σ) (hF.mul hK)
      (hG.mul hK)]
  ring

theorem covar_symm (β : ℝ) (g : Site → ℝ) (F G : (Site → Bool) → ℝ) :
    covar β g F G = covar β g G F := ProbabilityTheory.covariance_comm _ _

theorem Dominated.continuous {A : Finset Site} {d : Site → ℝ} {F : (Site → Bool) → ℝ}
    (h : Dominated A d F) : Continuous F := (isLocal_of_dependsOn h.dependsOn).continuous

theorem linearSum_continuous (A : Finset Site) (d : Site → ℝ) : Continuous (linearSum A d) :=
  (isLocal_of_dependsOn (dependsOn_linearSum A d)).continuous

/-- FKG with both signs: the covariance of two dominated functions is at most the covariance of
their linear majorants. -/
theorem abs_covar_le_linear (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (g : Site → ℝ)
    {A B : Finset Site} {d e : Site → ℝ} {D E : (Site → Bool) → ℝ} (hD : Dominated A d D)
    (hE : Dominated B e E) :
    |covar β g D E| ≤ covar β g (linearSum A d) (linearSum B e) := by
  have hDc := hD.continuous
  have hEc := hE.continuous
  have hS := linearSum_continuous A d
  have hT := linearSum_continuous B e
  have p1 : Continuous fun σ => linearSum A d σ + D σ := by fun_prop
  have m1 : Continuous fun σ => linearSum A d σ - D σ := by fun_prop
  have p2 : Continuous fun σ => linearSum B e σ + E σ := by fun_prop
  have m2 : Continuous fun σ => linearSum B e σ - E σ := by fun_prop
  have h1 := covar_nonneg hβ hplus g p1 p2 hD.add_mono hE.add_mono
  have h2 := covar_nonneg hβ hplus g m1 m2 hD.sub_mono hE.sub_mono
  have h3 := covar_nonneg hβ hplus g p1 m2 hD.add_mono hE.sub_mono
  have h4 := covar_nonneg hβ hplus g m1 p2 hD.sub_mono hE.add_mono
  have right_add : ∀ {F : (Site → Bool) → ℝ}, Continuous F →
      covar β g F (fun σ => linearSum B e σ + E σ)
        = covar β g F (linearSum B e) + covar β g F E := fun {F} hF => by
    rw [covar_symm, covar_add_left β g hT hEc hF, covar_symm β g _ F, covar_symm β g E F]
  have right_sub : ∀ {F : (Site → Bool) → ℝ}, Continuous F →
      covar β g F (fun σ => linearSum B e σ - E σ)
        = covar β g F (linearSum B e) - covar β g F E := fun {F} hF => by
    rw [covar_symm, covar_sub_left β g hT hEc hF, covar_symm β g _ F, covar_symm β g E F]
  rw [covar_add_left β g hS hDc p2, right_add hS, right_add hDc] at h1
  rw [covar_sub_left β g hS hDc m2, right_sub hS, right_sub hDc] at h2
  rw [covar_add_left β g hS hDc m2, right_sub hS, right_sub hDc] at h3
  rw [covar_sub_left β g hS hDc p2, right_add hS, right_add hDc] at h4
  rw [abs_le]
  constructor <;> linarith

/-! ### Translations -/

theorem boxExpect_translate (β h : ℝ) {Λ Λ' : Finset Site} (a : Site)
    (hΛ : ∀ y, y ∈ Λ' ↔ y - a ∈ Λ) (F : (Site → Bool) → ℝ) :
    boxExpect β Λ' (fun _ => h) F = boxExpect β Λ (fun _ => h) fun σ => F fun z => σ (z - a) := by
  let e : Λ' ≃ Λ :=
    { toFun := fun v => ⟨v.1 - a, (hΛ _).mp v.2⟩
      invFun := fun w => ⟨w.1 + a, (hΛ _).mpr (by rw [add_sub_cancel_right]; exact w.2)⟩
      left_inv := fun v => by apply Subtype.ext; simp
      right_inv := fun w => by apply Subtype.ext; simp }
  rw [boxExpect, boxExpect, ← gibbsMean_relabel e (fun u v : Λ' => coupling β u v)
    (fun u v : Λ => coupling β u v) (fun _ => h) (fun _ => h) (fun u v => ?_) fun _ => rfl]
  · congr 1
    funext σ
    refine congrArg F (funext fun z => ?_)
    by_cases hz : z ∈ Λ'
    · have hz' : z - a ∈ Λ := (hΛ z).mp hz
      simp only [extend, hz, hz', dite_true]
      refine congrArg σ (Subtype.ext ?_)
      change z = z - a + a
      rw [sub_add_cancel]
    · have hz' : z - a ∉ Λ := fun h => hz ((hΛ z).mpr h)
      simp only [extend, hz, hz', dite_false]
  · change coupling β _ _ = coupling β ((u : Site) - a) ((v : Site) - a)
    simp only [coupling, adjacent_sub]

/-- The state in a constant field is invariant under translations. -/
theorem stateExpect_translate (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (h : ℝ)
    (a : Site) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    stateExpect β (constField h) F
      = stateExpect β (constField h) fun σ => F fun z => σ (z - a) := by
  have h1 := tendsto_boxExpect hβ hplus (constField h) (l := atTop)
    (Λ := fun n : ℕ => (cube n).image (· + a)) (G := fun _ => constField h) (fun m => by
      obtain ⟨M, hM⟩ := exists_cube_superset ((cube m).image (· - a))
      filter_upwards [eventually_ge_atTop M] with n hn y hy
      exact Finset.mem_image.mpr ⟨y - a, hM n hn (Finset.mem_image_of_mem _ hy),
        sub_add_cancel y a⟩) (fun _ => Eventually.of_forall fun _ _ _ => rfl) hF
  have hshift : Continuous fun (σ : Site → Bool) z => σ (z - a) :=
    continuous_pi fun z => continuous_apply (z - a)
  have h2 := tendsto_boxExpect_cube hβ hplus (constField h) (hF.comp hshift)
  refine tendsto_nhds_unique h1 (h2.congr fun n => (boxExpect_translate β h a (fun y => ?_) F).symm)
  constructor
  · intro hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    simpa using hw
  · intro hy
    exact Finset.mem_image.mpr ⟨y - a, hy, sub_add_cancel y a⟩

theorem covar_spin_translate (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (h : ℝ)
    (x y : Site) :
    covar β (constField h) (fun σ => spin (σ x)) (fun σ => spin (σ y))
      = covar β (constField h) (fun σ => spin (σ 0)) fun σ => spin (σ (y - x)) := by
  have h1 := stateExpect_translate hβ hplus h x
    ((continuous_spin_apply x).mul (continuous_spin_apply y))
  rw [covar_eq β _ (continuous_spin_apply x) (continuous_spin_apply y),
    covar_eq β _ (continuous_spin_apply 0) (continuous_spin_apply (y - x)),
    stateExpect_spin hβ hplus, stateExpect_spin hβ hplus, stateExpect_spin hβ hplus,
    stateExpect_spin hβ hplus]
  congr 1
  refine h1.trans ?_
  simp only [Pi.mul_apply, sub_self]

/-- The covariance of two linear combinations of spins. -/
theorem covar_linearSum_linearSum (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (h : ℝ)
    (A B : Finset Site) (d e : Site → ℝ) :
    covar β (constField h) (linearSum A d) (linearSum B e)
      = ∑ x ∈ A, ∑ y ∈ B, d x * e y
          * covar β (constField h) (fun σ => spin (σ 0)) fun σ => spin (σ (y - x)) := by
  rw [covar_linearSum_right hβ hplus _ (linearSum_continuous A d), Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [covar_symm, covar_linearSum_right hβ hplus _ (continuous_spin_apply y), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [covar_symm, covar_spin_translate hβ hplus]
  ring

/-! ### Smears -/

theorem blockField_sub_le {f : 𝓢(Space, ℝ)} (hf : HasCompactSupport f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) {s R : ℝ} (hs : 0 < s) (hR : 1 ≤ R) {A : Finset Site}
    (hA : testSites f R ⊆ A) {σ τ : Site → Bool} (h : σ ≤ τ) :
    |blockField s R τ f - blockField s R σ f|
      ≤ linearSum A (fun _ => s⁻¹ * M) τ - linearSum A (fun _ => s⁻¹ * M) σ := by
  rw [blockField_eq_sum s hR τ hf hA, blockField_eq_sum s hR σ hf hA, linearSum, linearSum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  have h1 : 0 ≤ spin (τ z) - spin (σ z) := sub_nonneg.mpr (spin_mono (h z))
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_pos (inv_pos.mpr hs)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hM _) (inv_pos.mpr hs).le) h1

/-- A Lipschitz function of finitely many smears has a linear majorant. -/
theorem dominated_smear {n : ℕ} {f : Fin n → 𝓢(Space, ℝ)} (hf : ∀ i, HasCompactSupport (f i))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i x, |f i x| ≤ M) {s R : ℝ} (hs : 0 < s) (hR : 1 ≤ R)
    {A : Finset Site} (hA : ∀ i, testSites (f i) R ⊆ A) {φ : (Fin n → ℝ) → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) :
    Dominated A (fun _ => K * (s⁻¹ * M)) fun σ => φ fun i => blockField s R σ (f i) := by
  have hd : 0 ≤ s⁻¹ * M := mul_nonneg (inv_pos.mpr hs).le hM0
  have key : ∀ σ τ : Site → Bool, σ ≤ τ →
      |(φ fun i => blockField s R τ (f i)) - φ fun i => blockField s R σ (f i)|
        ≤ linearSum A (fun _ => K * (s⁻¹ * M)) τ - linearSum A (fun _ => K * (s⁻¹ * M)) σ := by
    intro σ τ h
    have h0 : 0 ≤ linearSum A (fun _ => s⁻¹ * M) τ - linearSum A (fun _ => s⁻¹ * M) σ :=
      sub_nonneg.mpr (linearSum_mono A (fun _ _ => hd) h)
    have h1 := hφ.dist_le_mul (fun i => blockField s R τ (f i)) fun i => blockField s R σ (f i)
    have h2 : dist (fun i => blockField s R τ (f i)) (fun i => blockField s R σ (f i))
        ≤ linearSum A (fun _ => s⁻¹ * M) τ - linearSum A (fun _ => s⁻¹ * M) σ :=
      (dist_pi_le_iff h0).mpr fun i => by
        rw [Real.dist_eq]
        exact blockField_sub_le (hf i) (hM i) hs hR (hA i) h
    have h3 : linearSum A (fun _ => K * (s⁻¹ * M)) τ - linearSum A (fun _ => K * (s⁻¹ * M)) σ
        = K * (linearSum A (fun _ => s⁻¹ * M) τ - linearSum A (fun _ => s⁻¹ * M) σ) := by
      have h4 : ∀ ξ, linearSum A (fun _ => K * (s⁻¹ * M)) ξ
          = K * linearSum A (fun _ => s⁻¹ * M) ξ := fun ξ => by
        rw [linearSum, linearSum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h4, h4, mul_sub]
    rw [h3, ← Real.dist_eq]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 K.2)
  refine ⟨fun _ _ => mul_nonneg K.2 hd, fun σ τ h => ?_, fun σ τ h => ?_, fun σ τ h => ?_⟩
  · refine congrArg φ (funext fun i => ?_)
    rw [blockField_eq_sum s hR σ (hf i) (hA i), blockField_eq_sum s hR τ (hf i) (hA i)]
    exact Finset.sum_congr rfl fun z hz => by rw [h z hz]
  · have := abs_le.mp (key σ τ h)
    simp only
    linarith [this.1]
  · have := abs_le.mp (key σ τ h)
    simp only
    linarith [this.2]

/-- A common ball for the supports and a common bound of finitely many compactly supported tests. -/
theorem exists_ball_bound {n : ℕ} (f : Fin n → 𝓢(Space, ℝ)) (hf : ∀ i, HasCompactSupport (f i)) :
    ∃ ρ M : ℝ, 0 ≤ ρ ∧ 0 ≤ M ∧ (∀ i x, f i x ≠ 0 → ‖x‖ ≤ ρ) ∧ ∀ i x, |f i x| ≤ M := by
  have h1 : ∀ i, ∃ ρ : ℝ, ∀ x, f i x ≠ 0 → ‖x‖ ≤ ρ := fun i => by
    obtain ⟨ρ, hρ⟩ := (hf i).isCompact.isBounded.exists_norm_le
    exact ⟨ρ, fun x hx => hρ x (subset_tsupport _ hx)⟩
  have h2 : ∀ i, ∃ M : ℝ, ∀ x, |f i x| ≤ M := fun i => by
    obtain ⟨M, hM⟩ := (hf i).exists_bound_of_continuous (f i).continuous
    exact ⟨M, hM⟩
  choose ρ hρ using h1
  choose M hM using h2
  refine ⟨∑ i, |ρ i|, ∑ i, |M i|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i x hx => ?_, fun i x => ?_⟩
  · exact ((hρ i x hx).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |ρ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  · exact ((hM i x).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

theorem norm_reflection (x : Space) : ‖timeReflection x‖ = ‖x‖ := by
  have h : ∀ i, ‖timeReflection x i‖ = ‖x i‖ := fun i => by
    rw [timeReflection_coord]
    split_ifs
    · exact norm_neg _
    · rfl
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [h]

/-! ### Averages at real radii -/

theorem realAverage_le_avg (hβ : 0 ≤ β) {r : ℝ} (hr : 1 ≤ r) :
    realAverage (stateCorr β) r ≤ avg β ⌊r⌋₊ := by
  have hn : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by simpa using hr)
  have hn0 : (0 : ℝ) < ⌊r⌋₊ := by exact_mod_cast hn
  have hS : 0 ≤ ∑ x ∈ cube ⌊r⌋₊, stateCorr β 2 ![0, x] :=
    Finset.sum_nonneg fun _ _ => stateCorr_nonneg hβ _
  exact div_le_div_of_nonneg_left hS (by positivity)
    (pow_le_pow_left₀ hn0.le (Nat.floor_le (by linarith)) 3)

theorem avg_le_realAverage (hβ : 0 ≤ β) {r : ℝ} (hr : 1 ≤ r) :
    avg β ⌊r⌋₊ / 8 ≤ realAverage (stateCorr β) r := by
  have hn : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by simpa using hr)
  have hn1 : (1 : ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast hn
  have hr2 : r ≤ 2 * ⌊r⌋₊ := by linarith [Nat.lt_floor_add_one r]
  have hS : 0 ≤ ∑ x ∈ cube ⌊r⌋₊, stateCorr β 2 ![0, x] :=
    Finset.sum_nonneg fun _ _ => stateCorr_nonneg hβ _
  rw [avg, cubeAverage, realAverage, div_div]
  refine div_le_div_of_nonneg_left hS (by positivity) ?_
  calc r ^ 3 ≤ (2 * (⌊r⌋₊ : ℝ)) ^ 3 := pow_le_pow_left₀ (by linarith) hr2 3
    _ = (⌊r⌋₊ : ℝ) ^ 3 * 8 := by ring

theorem norm_site_ge (z : Site) : |(z 0 : ℝ)| ≤ ‖z‖ := by
  have h := norm_le_pi_norm z 0
  rwa [Int.norm_eq_abs] at h

/-! ### Decay -/

/-- Covariances of Lipschitz functions of smears decay in the distance in time, uniformly in `R`. -/
theorem exists_smear_decay {Δ : ℝ} (hin : CriticalInputs Δ) (hbounds : PairBounds) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n m : ℕ} (f : Fin n → 𝓢(Space, ℝ)) (g : Fin m → 𝓢(Space, ℝ)),
      (∀ i, HasCompactSupport (f i)) → (∀ i, tsupport (f i) ⊆ {x | 0 < x 0}) →
      (∀ j, HasCompactSupport (g j)) → (∀ j, tsupport (g j) ⊆ {x | 0 < x 0}) →
      ∀ (φ : (Fin n → ℝ) → ℝ) (ψ : (Fin m → ℝ) → ℝ) (K K' : ℝ≥0), LipschitzWith K φ →
      LipschitzWith K' ψ → ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → ∀ᶠ R : ℝ in atTop,
        |covar criticalCoupling (constField (1 / criticalScale R))
            (fun σ => φ fun i => blockField (criticalScale R) R σ (pullTest timeReflection (f i)))
            fun σ => ψ fun j => blockField (criticalScale R) R σ (pullTest (timeShift u) (g j))|
          ≤ C * Real.exp (-(c * u)) := by
  have hβ := criticalCoupling_nonneg
  have hplus := hin.tendsto_plus
  obtain ⟨c, C, R₀, hc, hC, hb⟩ := hbounds 1 1 one_pos le_rfl
  obtain ⟨ε, K₀, hA⟩ := exists_avgBounds hβ hin.pair hin.ratio
  obtain ⟨c₂, hc₂, hscale⟩ := hA.exists_le_blockScale_sq hβ
  refine ⟨c, hc, fun {n m} f g hf hf' hg hg' φ ψ K K' hφ hψ => ?_⟩
  obtain ⟨ρ, M, hρ, hM, hfρ, hfM⟩ := exists_ball_bound f hf
  obtain ⟨ρ', M', hρ', hM', hgρ, hgM⟩ := exists_ball_bound g hg
  set P : ℝ := (2 * ρ + 1) ^ 3 with hP
  set P' : ℝ := (2 * ρ' + 1) ^ 3 with hP'
  have hP0 : 0 ≤ P := by positivity
  have hP0' : 0 ≤ P' := by positivity
  refine ⟨K * M * (K' * M') * (P * P') * (C / c₂), fun u hu => ?_⟩
  filter_upwards [eventually_ge_atTop (max R₀ 1)] with R hR
  have hR0 : R₀ ≤ R := (le_max_left _ _).trans hR
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hRpos : 0 < R := by linarith
  have hs : 0 < criticalScale R := blockScale_pos hβ hR1
  have hsq : c₂ * (R ^ 6 * avg criticalCoupling ⌊R⌋₊) ≤ criticalScale R ^ 2 := hscale R hR1
  have hN : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR1)
  have ha := avg_pos hβ hN
  set s := criticalScale R with hsdef
  set A : Finset Site := (siteBall 0 ρ R).filter fun z => z 0 < 0 with hAdef
  set B : Finset Site := (siteBall (EuclideanSpace.single 0 u) ρ' R).filter
    fun z => u * R < (z 0 : ℝ) with hBdef
  -- the supports
  have hAsub : ∀ i, testSites (pullTest timeReflection (f i)) R ⊆ A := fun i z hz => by
    have h1 : f i (timeReflection (scaled R z)) ≠ 0 :=
      (mem_testSites (hasCompactSupport_pullTest _ (hf i)) hRpos).mp hz
    have h2 : 0 < timeReflection (scaled R z) 0 := hf' i (subset_tsupport _ h1)
    rw [timeReflection_coord, if_pos rfl] at h2
    refine Finset.mem_filter.mpr ⟨mem_siteBall hRpos ?_, ?_⟩
    · rw [sub_zero, ← norm_reflection]
      exact hfρ i _ h1
    · have h3 : (z 0 : ℝ) / R < 0 := by
        have h4 : 0 < -((z 0 : ℝ) / R) := h2
        linarith
      have h5 : (z 0 : ℝ) < 0 := by
        by_contra h6
        exact absurd (div_nonneg (not_lt.mp h6) hRpos.le) (not_le.mpr h3)
      exact_mod_cast h5
  have hBsub : ∀ j, testSites (pullTest (timeShift u) (g j)) R ⊆ B := fun j z hz => by
    have h1 : g j (timeShift u (scaled R z)) ≠ 0 :=
      (mem_testSites (hasCompactSupport_pullTest _ (hg j)) hRpos).mp hz
    have h2 : 0 < timeShift u (scaled R z) 0 := hg' j (subset_tsupport _ h1)
    rw [timeShift_coord, if_pos rfl] at h2
    refine Finset.mem_filter.mpr ⟨mem_siteBall hRpos ?_, ?_⟩
    · rw [← timeShift_apply]
      exact hgρ j _ h1
    · have h3 : u < (z 0 : ℝ) / R := by
        have h4 : 0 < (z 0 : ℝ) / R - u := h2
        linarith
      exact (lt_div_iff₀ hRpos).mp h3
  have hd1 := dominated_smear (fun i => hasCompactSupport_pullTest timeReflection (hf i)) hM
    (fun i x => hfM i (timeReflection x)) hs hR1 hAsub hφ
  have hd2 := dominated_smear (fun j => hasCompactSupport_pullTest (timeShift u) (hg j)) hM'
    (fun j x => hgM j (timeShift u x)) hs hR1 hBsub hψ
  refine (abs_covar_le_linear hβ hplus _ hd1 hd2).trans ?_
  rw [covar_linearSum_linearSum hβ hplus]
  -- every pair is far apart
  set κ : ℝ := C * avg criticalCoupling ⌊R⌋₊ * Real.exp (-(c * u)) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hpair : ∀ x ∈ A, ∀ y ∈ B, covar criticalCoupling (constField (1 / s))
      (fun σ => spin (σ 0)) (fun σ => spin (σ (y - x))) ≤ κ := fun x hx y hy => by
    have hx0 : ((x 0 : ℤ) : ℝ) < 0 := by exact_mod_cast (Finset.mem_filter.mp hx).2
    have hy0 : u * R < (y 0 : ℝ) := (Finset.mem_filter.mp hy).2
    have hfar : u * R ≤ ‖y - x‖ := by
      refine le_trans ?_ (norm_site_ge (y - x))
      refine le_trans ?_ (le_abs_self _)
      rw [Pi.sub_apply]
      push_cast
      linarith
    have huR : R ≤ u * R := by nlinarith
    have h1 := (hb 1 R (by simp) (by simp) hR0 (y - x)).2
    rw [max_eq_right (by linarith : (1 : ℝ) ≤ ‖y - x‖),
      min_eq_right (by linarith : R ≤ ‖y - x‖)] at h1
    refine le_trans h1 ?_
    have hexp : Real.exp (-(c * ‖y - x‖ / R)) ≤ Real.exp (-(c * u)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff, le_div_iff₀ hRpos, mul_assoc]
      exact mul_le_mul_of_nonneg_left hfar hc.le
    have hreal : realAverage criticalCorr R ≤ avg criticalCoupling ⌊R⌋₊ := realAverage_le_avg hβ hR1
    exact mul_le_mul (mul_le_mul_of_nonneg_left hreal hC.le) hexp (Real.exp_pos _).le
      (by positivity)
  have hcardA : (A.card : ℝ) ≤ P * R ^ 3 :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (card_siteBall_le 0 hρ hR1)
  have hcardB : (B.card : ℝ) ≤ P' * R ^ 3 :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (card_siteBall_le _ hρ' hR1)
  set d : ℝ := K * (s⁻¹ * M) with hd
  set e : ℝ := K' * (s⁻¹ * M') with he
  have hd0 : 0 ≤ d := by positivity
  have he0 : 0 ≤ e := by positivity
  have hsum : ∑ x ∈ A, ∑ y ∈ B, d * e * covar criticalCoupling (constField (1 / s))
      (fun σ => spin (σ 0)) (fun σ => spin (σ (y - x))) ≤ A.card * (B.card * (d * e * κ)) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun y hy => ?_
    exact mul_le_mul_of_nonneg_left (hpair x hx y hy) (mul_nonneg hd0 he0)
  refine hsum.trans ?_
  have hbound : R ^ 6 * avg criticalCoupling ⌊R⌋₊ * (s⁻¹ * s⁻¹) ≤ 1 / c₂ := by
    rw [le_div_iff₀ hc₂, ← mul_inv, ← div_eq_mul_inv, div_mul_eq_mul_div,
      div_le_one (by positivity)]
    calc R ^ 6 * avg criticalCoupling ⌊R⌋₊ * c₂
        = c₂ * (R ^ 6 * avg criticalCoupling ⌊R⌋₊) := by ring
      _ ≤ s ^ 2 := hsq
      _ = s * s := by ring
  calc (A.card : ℝ) * (B.card * (d * e * κ))
      ≤ (P * R ^ 3) * ((P' * R ^ 3) * (d * e * κ)) := by gcongr
    _ = K * M * (K' * M') * (P * P') * C * Real.exp (-(c * u))
          * (R ^ 6 * avg criticalCoupling ⌊R⌋₊ * (s⁻¹ * s⁻¹)) := by
        rw [hd, he, hκ]; ring
    _ ≤ K * M * (K' * M') * (P * P') * C * Real.exp (-(c * u)) * (1 / c₂) := by gcongr
    _ = K * M * (K' * M') * (P * P') * (C / c₂) * Real.exp (-(c * u)) := by ring

/-! ### The lower bound -/

/-- The covariance of two nonnegative smears stays away from zero. -/
theorem exists_smear_cov_lower {Δ : ℝ} (hin : CriticalInputs Δ) (hbounds : PairBounds)
    {f g : 𝓢(Space, ℝ)} (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hfi : 0 < ∫ x, f x) (hgi : 0 < ∫ x, g x) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ R : ℝ in atTop,
      κ ≤ covar criticalCoupling (constField (1 / criticalScale R))
        (fun σ => blockField (criticalScale R) R σ f)
        fun σ => blockField (criticalScale R) R σ g := by
  have hβ := criticalCoupling_nonneg
  have hplus := hin.tendsto_plus
  obtain ⟨c, C, R₀, hc, hC, hb⟩ := hbounds 1 1 one_pos le_rfl
  obtain ⟨ε, K₀, hA⟩ := exists_avgBounds hβ hin.pair hin.ratio
  have hK₀ : 0 < K₀ := hA.K_pos hβ
  obtain ⟨C₃, hC₃, hscale⟩ := hA.exists_blockScale_sq_le hβ
  obtain ⟨ρ, hρ⟩ := hf.isCompact.isBounded.exists_norm_le
  obtain ⟨ρ', hρ'⟩ := hg.isCompact.isBounded.exists_norm_le
  set N : ℝ := |ρ| + |ρ'| + 1 with hNdef
  set I : ℝ := ∫ x, f x with hI
  set I' : ℝ := ∫ x, g x with hI'
  refine ⟨c / (8 * K₀) * Real.exp (-(C * N)) * (I / 2 * (I' / 2)) / C₃, by positivity, ?_⟩
  have hsumf := (tendsto_riemann (test_schwartz f)).eventually_const_lt (half_lt_self hfi)
  have hsumg := (tendsto_riemann (test_schwartz g)).eventually_const_lt (half_lt_self hgi)
  filter_upwards [eventually_ge_atTop (max R₀ 1), hsumf, hsumg] with R hR hSf hSg
  have hR0 : R₀ ≤ R := (le_max_left _ _).trans hR
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hRpos : 0 < R := by linarith
  have hs : 0 < criticalScale R := blockScale_pos hβ hR1
  have hsq : criticalScale R ^ 2 ≤ C₃ * (R ^ 6 * avg criticalCoupling ⌊R⌋₊) := hscale R hR1
  have hNR : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR1)
  have ha := avg_pos hβ hNR
  set s := criticalScale R with hsdef
  set A := testSites f R with hAdef
  set B := testSites g R with hBdef
  have h1 : (fun σ => blockField s R σ f) = linearSum A fun z => s⁻¹ * f (scaled R z) :=
    funext fun σ => blockField_eq_sum s hR1 σ hf subset_rfl
  have h2 : (fun σ => blockField s R σ g) = linearSum B fun z => s⁻¹ * g (scaled R z) :=
    funext fun σ => blockField_eq_sum s hR1 σ hg subset_rfl
  rw [h1, h2, covar_linearSum_linearSum hβ hplus]
  -- the distance of two sites of the supports
  have hsite : ∀ {z : Site} {r : ℝ}, ‖scaled R z‖ ≤ r → ‖z‖ ≤ r * R := fun {z r} hz => by
    have hr : 0 ≤ r := (norm_nonneg _).trans hz
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hr hRpos.le)).mpr fun i => ?_
    rw [Int.norm_eq_abs, abs_scaled_apply hRpos, mul_comm]
    exact mul_le_mul_of_nonneg_right (((Real.norm_eq_abs _).symm.trans_le
      (PiLp.norm_apply_le (scaled R z) i)).trans hz) hRpos.le
  set κ : ℝ := c / (8 * K₀) * Real.exp (-(C * N)) * avg criticalCoupling ⌊R⌋₊ with hκ
  have hpair : ∀ x ∈ A, ∀ y ∈ B, κ ≤ covar criticalCoupling (constField (1 / s))
      (fun σ => spin (σ 0)) (fun σ => spin (σ (y - x))) := fun x hx y hy => by
    have hx1 := hsite ((hρ _ (subset_tsupport _ ((mem_testSites hf hRpos).mp hx))).trans
      (le_abs_self ρ))
    have hy1 := hsite ((hρ' _ (subset_tsupport _ ((mem_testSites hg hRpos).mp hy))).trans
      (le_abs_self ρ'))
    have hnear : max 1 ‖y - x‖ ≤ N * R := by
      refine max_le ?_ ((norm_sub_le y x).trans ?_)
      · rw [hNdef]; nlinarith [abs_nonneg ρ, abs_nonneg ρ', mul_nonneg (abs_nonneg ρ) hRpos.le,
          mul_nonneg (abs_nonneg ρ') hRpos.le]
      · rw [hNdef]; nlinarith
    have h3 := (hb 1 R (by simp) (by simp) hR0 (y - x)).1
    set r : ℝ := min (max 1 ‖y - x‖) R with hr
    have hr1 : 1 ≤ r := le_min (le_max_left _ _) hR1
    have hrR : r ≤ R := min_le_right _ _
    refine le_trans ?_ h3
    have h4 : avg criticalCoupling ⌊R⌋₊ / (8 * K₀) ≤ realAverage criticalCorr r := by
      have h5 : avg criticalCoupling ⌊r⌋₊ / 8 ≤ realAverage criticalCorr r :=
        avg_le_realAverage hβ hr1
      have h6 := hA.avg_le hβ (Nat.le_floor (by simpa using hr1) : 1 ≤ ⌊r⌋₊) (Nat.floor_mono hrR)
      refine le_trans ?_ h5
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h7 : Real.exp (-(C * N)) ≤ Real.exp (-(C * max 1 ‖y - x‖ / R)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff, div_le_iff₀ hRpos, mul_assoc]
      exact mul_le_mul_of_nonneg_left hnear hC.le
    calc κ = c * (avg criticalCoupling ⌊R⌋₊ / (8 * K₀)) * Real.exp (-(C * N)) := by rw [hκ]; ring
      _ ≤ c * realAverage criticalCorr r * Real.exp (-(C * max 1 ‖y - x‖ / R)) := by
        have h8 : 0 ≤ realAverage criticalCorr r := le_trans (by positivity) h4
        gcongr
  have hfs : 0 ≤ s⁻¹ := (inv_pos.mpr hs).le
  have hlow : ∑ x ∈ A, ∑ y ∈ B, s⁻¹ * f (scaled R x) * (s⁻¹ * g (scaled R y)) * κ
      ≤ ∑ x ∈ A, ∑ y ∈ B, s⁻¹ * f (scaled R x) * (s⁻¹ * g (scaled R y))
        * covar criticalCoupling (constField (1 / s)) (fun σ => spin (σ 0))
          fun σ => spin (σ (y - x)) :=
    Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_left (hpair x hx y hy)
        (mul_nonneg (mul_nonneg hfs (hf0 _)) (mul_nonneg hfs (hg0 _)))
  refine le_trans ?_ hlow
  have hfactor : ∑ x ∈ A, ∑ y ∈ B, s⁻¹ * f (scaled R x) * (s⁻¹ * g (scaled R y)) * κ
      = s⁻¹ * s⁻¹ * κ * ((∑ x ∈ A, f (scaled R x)) * ∑ y ∈ B, g (scaled R y)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have htsum : ∀ {k : 𝓢(Space, ℝ)}, HasCompactSupport k →
      ∑' z : Site, k (scaled R z) = ∑ z ∈ testSites k R, k (scaled R z) := fun {k} hk =>
    tsum_eq_sum fun z hz => by
      by_contra h
      exact hz ((mem_testSites hk hRpos).mpr h)
  rw [htsum hf, lt_div_iff₀ (by positivity)] at hSf
  rw [htsum hg, lt_div_iff₀ (by positivity)] at hSg
  rw [hfactor]
  have hκ0 : 0 < κ := by positivity
  have hinv : 1 / C₃ ≤ s⁻¹ * s⁻¹ * (R ^ 6 * avg criticalCoupling ⌊R⌋₊) := by
    rw [div_le_iff₀ hC₃, ← mul_inv, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc 1 * (s * s) = s ^ 2 := by ring
      _ ≤ C₃ * (R ^ 6 * avg criticalCoupling ⌊R⌋₊) := hsq
      _ = R ^ 6 * avg criticalCoupling ⌊R⌋₊ * C₃ := by ring
  calc c / (8 * K₀) * Real.exp (-(C * N)) * (I / 2 * (I' / 2)) / C₃
      = c / (8 * K₀) * Real.exp (-(C * N)) * (I / 2 * (I' / 2)) * (1 / C₃) := by ring
    _ ≤ c / (8 * K₀) * Real.exp (-(C * N)) * (I / 2 * (I' / 2))
        * (s⁻¹ * s⁻¹ * (R ^ 6 * avg criticalCoupling ⌊R⌋₊)) := by gcongr
    _ = s⁻¹ * s⁻¹ * κ * ((I / 2 * R ^ 3) * (I' / 2 * R ^ 3)) := by rw [hκ]; ring
    _ ≤ s⁻¹ * s⁻¹ * κ * ((∑ x ∈ A, f (scaled R x)) * ∑ y ∈ B, g (scaled R y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hSf.le hSg.le (by positivity)
          (Finset.sum_nonneg fun _ _ => hf0 _)) (by positivity)

end IsingMag

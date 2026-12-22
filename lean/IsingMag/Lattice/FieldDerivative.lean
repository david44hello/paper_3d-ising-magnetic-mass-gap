-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Susceptibility
public import IsingMag.Lattice.SmearCovariance

/-!
# The derivative of a local expectation in the field

* `GHS.spinCov_le`, `covar_spin_antitone`: raising a nonnegative field lowers the covariance of two
  spins, by the inequality of Griffiths, Hurst and Sherman.
* `exists_covar_majorant`: the covariances of a local function with the single spins are dominated by
  one summable function, for all fields that are at least `a > 0`.
* `hasDerivAt_stateExpect_raise`: the derivative of a local expectation when the field is raised on a
  finite set.
* `hasDerivAt_stateExpect`: for `h > 0` the derivative of `E_h[F]` is the sum of the covariances of
  `F` with all spins.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingMag

/-! ### The inequality of Griffiths, Hurst and Sherman for two spins -/

namespace GHS

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem hasDerivAt_spinCov (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g φ : V → ℝ) (x y : V) (s : ℝ) :
    HasDerivAt (fun s => gibbsMean J (fun v => g v + s * φ v) (fun σ => spin (σ x) * spin (σ y))
        - spinMean J (fun v => g v + s * φ v) x * spinMean J (fun v => g v + s * φ v) y)
      (∑ z, φ z * (
        gibbsMean J (fun v => g v + s * φ v) (fun σ => spin (σ x) * spin (σ y) * spin (σ z))
          - gibbsMean J (fun v => g v + s * φ v) (fun σ => spin (σ x) * spin (σ y))
            * spinMean J (fun v => g v + s * φ v) z
          - gibbsMean J (fun v => g v + s * φ v) (fun σ => spin (σ x) * spin (σ z))
            * spinMean J (fun v => g v + s * φ v) y
          - gibbsMean J (fun v => g v + s * φ v) (fun σ => spin (σ y) * spin (σ z))
            * spinMean J (fun v => g v + s * φ v) x
          + 2 * spinMean J (fun v => g v + s * φ v) x * spinMean J (fun v => g v + s * φ v) y
            * spinMean J (fun v => g v + s * φ v) z)) s := by
  have h1 := hasDerivAt_gibbsMean_line J hJ g φ (fun σ => spin (σ x) * spin (σ y)) s
  have h2 := hasDerivAt_gibbsMean_line J hJ g φ (fun σ => spin (σ x)) s
  have h3 := hasDerivAt_gibbsMean_line J hJ g φ (fun σ => spin (σ y)) s
  refine (h1.sub (h2.mul h3)).congr_deriv ?_
  simp only [gibbsMean_mul_linearSpin, gibbsMean_linearSpin, Finset.mul_sum, sub_mul, mul_sub,
    Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [spinMean]
  ring

/-- Raising a nonnegative field lowers the covariance of two spins. -/
theorem spinCov_le (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) {g φ : V → ℝ} (hg : ∀ v, 0 ≤ g v)
    (hφ : ∀ v, 0 ≤ φ v) (x y : V) :
    gibbsMean J (fun v => g v + φ v) (fun σ => spin (σ x) * spin (σ y))
        - spinMean J (fun v => g v + φ v) x * spinMean J (fun v => g v + φ v) y
      ≤ gibbsMean J g (fun σ => spin (σ x) * spin (σ y)) - spinMean J g x * spinMean J g y := by
  have hC := hasDerivAt_spinCov J hJ g φ x y
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    (fun t _ => (hC t).continuousAt.continuousWithinAt)
    (fun t _ => (hC t).differentiableAt.differentiableWithinAt) fun t ht => by
      rw [(hC t).deriv]
      have ht0 : 0 ≤ t := interior_subset ht
      exact Finset.sum_nonpos fun z _ => mul_nonpos_of_nonneg_of_nonpos (hφ z)
        (third_cumulant_nonpos J hJ _ (fun v => add_nonneg (hg v) (mul_nonneg ht0 (hφ v))) x y z)
  have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  simpa only [one_mul, zero_mul, add_zero] using h

end GHS

variable {β : ℝ}

theorem boxCov_spin_antitone (hβ : 0 ≤ β) {Λ : Finset Site} {g k : Site → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hgk : ∀ x, g x ≤ k x) {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    boxCov β Λ k (fun σ => spin (σ x)) (fun σ => spin (σ y))
      ≤ boxCov β Λ g (fun σ => spin (σ x)) fun σ => spin (σ y) := by
  have hterm : ∀ g : Site → ℝ, boxCov β Λ g (fun σ => spin (σ x)) (fun σ => spin (σ y))
      = gibbsMean (fun u v : Λ => coupling β u v) (fun u : Λ => g u)
          (fun σ => spin (σ ⟨x, hx⟩) * spin (σ ⟨y, hy⟩))
        - spinMean (fun u v : Λ => coupling β u v) (fun u : Λ => g u) ⟨x, hx⟩
          * spinMean (fun u v : Λ => coupling β u v) (fun u : Λ => g u) ⟨y, hy⟩ := fun g => by
    simp only [boxCov, boxExpect, spinMean, extend, hx, hy, dite_true]
  have h := GHS.spinCov_le (fun u v : Λ => coupling β u v) (fun u v => coupling_nonneg hβ _ _)
    (g := fun u : Λ => g u) (φ := fun u : Λ => k u - g u) (fun v => hg v)
    (fun v => sub_nonneg.mpr (hgk v)) ⟨x, hx⟩ ⟨y, hy⟩
  simp only [add_sub_cancel] at h
  rw [hterm, hterm]
  exact h

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- Raising a nonnegative field lowers the covariance of two spins in infinite volume. -/
theorem covar_spin_antitone {g k : Site → ℝ} (hg : ∀ x, 0 ≤ g x) (hgk : ∀ x, g x ≤ k x)
    (x y : Site) :
    covar β k (fun σ => spin (σ x)) (fun σ => spin (σ y))
      ≤ covar β g (fun σ => spin (σ x)) fun σ => spin (σ y) := by
  refine le_of_tendsto_of_tendsto
    (tendsto_boxCov_cube hβ hplus k (continuous_spin_apply x) (continuous_spin_apply y))
    (tendsto_boxCov_cube hβ hplus g (continuous_spin_apply x) (continuous_spin_apply y)) ?_
  obtain ⟨N, hN⟩ := exists_cube_superset {x, y}
  filter_upwards [eventually_ge_atTop N] with n hn
  exact boxCov_spin_antitone hβ hg hgk (hN n hn (by simp)) (hN n hn (by simp))

/-- The covariance of a bounded function of the spins in `A` with one spin. -/
theorem abs_covar_spin_le_sum (g : Site → ℝ) {A : Finset Site} {F : (Site → Bool) → ℝ}
    (hdep : DependsOn F (A : Set Site)) {M : ℝ} (hM : ∀ σ, |F σ| ≤ M) (y : Site) :
    |covar β g F fun σ => spin (σ y)|
      ≤ M * ∑ a ∈ A, covar β g (fun σ => spin (σ a)) fun σ => spin (σ y) := by
  have hy : Dominated {y} (fun _ => 1) fun σ : Site → Bool => spin (σ y) :=
    dominated_of_bounded (by simpa using dependsOn_spin y) fun σ => by
      cases σ y <;> simp [spin]
  have h := abs_covar_le_linear hβ hplus g (dominated_of_bounded hdep hM) hy
  rw [covar_linearSum_right hβ hplus g (linearSum_continuous A _), Finset.sum_singleton, one_mul,
    covar_symm β g (linearSum A _), covar_linearSum_right hβ hplus g (continuous_spin_apply y),
    ← Finset.mul_sum] at h
  refine h.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun a _ => covar_symm β g _ _

/-- One summable function dominates the covariances of a local function with the single spins, for
all fields that are at least `a > 0`. -/
theorem exists_covar_majorant {F : (Site → Bool) → ℝ} (hF : IsLocal F) {a : ℝ} (ha : 0 < a) :
    ∃ b : Site → ℝ, Summable b ∧ ∀ g : Site → ℝ, (∀ x, a ≤ g x) → ∀ y,
      |covar β g F fun σ => spin (σ y)| ≤ b y := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  obtain ⟨m, hm⟩ := hF
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => true)
  refine ⟨fun y => M * ∑ x ∈ cube m, covar β (constField a) (fun σ => spin (σ x))
    fun σ => spin (σ y), ?_, fun g hg y => ?_⟩
  · refine (summable_sum fun x _ => ?_).mul_left M
    simp only [covar_eq_pairCov hβ hplus a x]
    exact (Equiv.subRight x).summable_iff.mpr (summable_pairCov hβ hplus ha)
  · refine (abs_covar_spin_le_sum hβ hplus g hm hM y).trans (mul_le_mul_of_nonneg_left ?_ hM0)
    exact Finset.sum_le_sum fun x _ => covar_spin_antitone hβ hplus (fun _ => ha.le) hg x y

/-- For `h > 0` the covariances of a local function with the single spins are absolutely
summable. -/
theorem summable_abs_covar_spin {F : (Site → Bool) → ℝ} (hF : IsLocal F) {h : ℝ} (hh : 0 < h) :
    Summable fun y => |covar β (constField h) F fun σ => spin (σ y)| := by
  obtain ⟨b, hb, hle⟩ := exists_covar_majorant hβ hplus hF hh
  exact hb.of_nonneg_of_le (fun _ => abs_nonneg _) (hle _ fun _ => le_rfl)

/-- For `h > 0` the covariances of a local function with the single spins are summable. -/
theorem summable_covar_spin {F : (Site → Bool) → ℝ} (hF : IsLocal F) {h : ℝ} (hh : 0 < h) :
    Summable fun y => covar β (constField h) F fun σ => spin (σ y) :=
  (summable_abs_covar_spin hβ hplus hF hh).of_abs

/-! ### Finite volume and infinite volume, uniformly in the field -/

/-- Local expectations in large cubes are close to the expectation in infinite volume, uniformly in
the field. -/
theorem exists_boxExpect_close {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ g : Site → ℝ,
      |boxExpect β (cube n) g F - stateExpect β g F| ≤ ε n := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  have hc := hF.continuous
  obtain ⟨m, hm⟩ := hF
  refine ⟨fun n => 6 * ((cube m).card * M) * plusMean β (n - m), ?_, ?_⟩
  · simpa using (hplus.comp (tendsto_sub_atTop_nat m)).const_mul (6 * ((cube m).card * M))
  · filter_upwards [eventually_ge_atTop m] with n hn g
    refine le_of_tendsto ((tendsto_boxExpect_cube hβ hplus g hc).const_sub _).abs ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    exact abs_boxExpect_sub_le_of_bounded hβ hm hM hn subset_rfl (cube_mono hN) fun _ _ => rfl

/-- The covariances of two local functions in large cubes are close to the covariance in infinite
volume, uniformly in the field. -/
theorem exists_boxCov_close {F K : (Site → Bool) → ℝ} (hF : IsLocal F) (hK : IsLocal K) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ g : Site → ℝ,
      |boxCov β (cube n) g F K - covar β g F K| ≤ ε n := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  obtain ⟨L, hL⟩ := hK.exists_bound
  obtain ⟨e₁, h1, h1'⟩ := exists_boxExpect_close hβ hplus (IsLocal.mul hβ hplus hF hK)
  obtain ⟨e₂, h2, h2'⟩ := exists_boxExpect_close hβ hplus hF
  obtain ⟨e₃, h3, h3'⟩ := exists_boxExpect_close hβ hplus hK
  have hboxK : ∀ n g, |boxExpect β (cube n) g K| ≤ L := fun n g => by
    have k1 := gibbsMean_mono (fun u v : cube n => coupling β u v) (fun u : cube n => g u)
      (F := fun _ => -L) (G := fun σ => K (extend (cube n) σ)) fun σ => (abs_le.mp (hL _)).1
    have k2 := gibbsMean_mono (fun u v : cube n => coupling β u v) (fun u : cube n => g u)
      (F := fun σ => K (extend (cube n) σ)) (G := fun _ => L) fun σ => (abs_le.mp (hL _)).2
    rw [gibbsMean_const] at k1 k2
    exact abs_le.mpr ⟨k1, k2⟩
  have hstateF : ∀ g, |stateExpect β g F| ≤ M := fun g => by
    have h := norm_integral_le_of_norm_le_const
      (μ := (fieldState β g : Measure (Site → Bool))) (f := F) (C := M)
      (Eventually.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hM σ))
    simpa [stateExpect] using h
  refine ⟨fun n => e₁ n + (e₂ n * L + M * e₃ n), ?_, ?_⟩
  · simpa using h1.add ((h2.mul_const L).add (h3.const_mul M))
  · filter_upwards [h1', h2', h3'] with n k1 k2 k3 g
    have hsplit : boxCov β (cube n) g F K - covar β g F K
        = (boxExpect β (cube n) g (fun σ => F σ * K σ) - stateExpect β g fun σ => F σ * K σ)
          - ((boxExpect β (cube n) g F - stateExpect β g F) * boxExpect β (cube n) g K
            + stateExpect β g F * (boxExpect β (cube n) g K - stateExpect β g K)) := by
      rw [covar_eq β g hF.continuous hK.continuous, boxCov]
      ring
    rw [hsplit]
    refine (abs_sub _ _).trans (add_le_add (k1 g) ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [abs_mul]
      exact mul_le_mul (k2 g) (hboxK n g) (abs_nonneg _) ((abs_nonneg _).trans (k2 g))
    · rw [abs_mul]
      exact mul_le_mul (hstateF g) (k3 g) (abs_nonneg _) ((abs_nonneg _).trans (hstateF g))

/-- The covariances of two local functions are close for fields that agree on a large cube, uniformly
in these fields. -/
theorem exists_covar_close {F K : (Site → Bool) → ℝ} (hF : IsLocal F) (hK : IsLocal K) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ g₁ g₂ : Site → ℝ,
      (∀ y ∈ cube n, g₁ y = g₂ y) → |covar β g₁ F K - covar β g₂ F K| ≤ ε n := by
  obtain ⟨ε, h, h'⟩ := exists_boxCov_close hβ hplus hF hK
  refine ⟨fun n => ε n + ε n, by simpa using h.add h, ?_⟩
  filter_upwards [h'] with n hn g₁ g₂ hg
  have heq : boxCov β (cube n) g₁ F K = boxCov β (cube n) g₂ F K := by
    simp only [boxCov, boxExpect_congr_field β hg]
  have h1 := abs_le.mp (hn g₁)
  have h2 := abs_le.mp (hn g₂)
  rw [heq] at h1
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### Raising the field on a finite set -/

omit hplus in
theorem hasDerivAt_boxExpect_raise {Λ Q : Finset Site} (hQ : Q ⊆ Λ) (g : Site → ℝ)
    (F : (Site → Bool) → ℝ) (s : ℝ) :
    HasDerivAt (fun s => boxExpect β Λ (raise g Q s) F)
      (boxCov β Λ (raise g Q s) F (linearSum Q fun _ => 1)) s := by
  have h := GHS.hasDerivAt_gibbsMean_line (fun u v : Λ => coupling β u v)
    (fun u v => coupling_nonneg hβ _ _) (fun u : Λ => g u)
    (fun v : Λ => 1 * if (v : Site) ∈ Q then 1 else 0) (fun σ => F (extend Λ σ)) s
  have hfield : ∀ s : ℝ, (fun v : Λ => g v + s * (1 * if (v : Site) ∈ Q then 1 else 0))
      = fun v : Λ => raise g Q s v := fun s => funext fun v => by rw [raise_apply, one_mul]
  have hlin : linearSpin (fun v : Λ => 1 * if (v : Site) ∈ Q then (1 : ℝ) else 0)
      = fun σ => linearSum Q (fun _ => 1) (extend Λ σ) :=
    funext fun σ => linearSpin_indicator Λ Q hQ 1 σ
  simp only [hfield, hlin] at h
  exact h

/-- The derivative of a local expectation in infinite volume, when the field is raised on the finite
set `Q`. -/
theorem hasDerivAt_stateExpect_raise {F : (Site → Bool) → ℝ} (hF : IsLocal F) (g : Site → ℝ)
    (Q : Finset Site) (s : ℝ) :
    HasDerivAt (fun s => stateExpect β (raise g Q s) F)
      (covar β (raise g Q s) F (linearSum Q fun _ => 1)) s := by
  obtain ⟨ε, hε, hle⟩ := exists_boxCov_close hβ hplus hF
    (isLocal_of_dependsOn (dependsOn_linearSum Q fun _ => 1))
  obtain ⟨N, hN⟩ := exists_cube_superset Q
  refine hasDerivAt_of_tendstoUniformlyOnFilter (l := atTop)
    (f := fun n s => boxExpect β (cube n) (raise g Q s) F)
    (f' := fun n s => boxCov β (cube n) (raise g Q s) F (linearSum Q fun _ => 1))
    (g' := fun s => covar β (raise g Q s) F (linearSum Q fun _ => 1)) ?_ ?_ ?_
  · rw [Metric.tendstoUniformlyOnFilter_iff]
    intro δ hδ
    have hev : ∀ᶠ n in atTop, ∀ s : ℝ, dist (covar β (raise g Q s) F (linearSum Q fun _ => 1))
        (boxCov β (cube n) (raise g Q s) F (linearSum Q fun _ => 1)) < δ := by
      filter_upwards [hle, hε.eventually_lt_const hδ] with n h1 h2 s
      rw [dist_comm, Real.dist_eq]
      exact (h1 _).trans_lt h2
    exact (hev.prod_inl _).mono fun q hq => hq q.2
  · exact ((eventually_ge_atTop N).prod_inl _).mono fun q hq =>
      hasDerivAt_boxExpect_raise hβ (hN q.1 hq) g F q.2
  · exact Eventually.of_forall fun s => tendsto_boxExpect_cube hβ hplus _ hF.continuous

/-! ### The derivative in a constant field -/

/-- **The derivative in the field.**  For `h > 0` and a function `F` of finitely many spins the
derivative of `E_h[F]` is the sum of the covariances of `F` with all spins. -/
theorem hasDerivAt_stateExpect {F : (Site → Bool) → ℝ} (hF : IsLocal F) {h : ℝ} (hh : 0 < h) :
    HasDerivAt (fun h => stateExpect β (constField h) F)
      (∑' y, covar β (constField h) F fun σ => spin (σ y)) h := by
  classical
  -- the field `s` on a cube and `a` outside
  set a : ℝ := h / 2 with ha_def
  have ha : 0 < a := half_pos hh
  let G : ℕ → ℝ → Site → ℝ := fun N s => raise (constField a) (cube N) (s - a)
  have hGin : ∀ N s, ∀ y ∈ cube N, G N s y = constField s y := fun N s y hy => by
    simp only [G, raise_apply, hy, ite_true, mul_one, constField, add_sub_cancel]
  have hGge : ∀ N s, a ≤ s → ∀ y, a ≤ G N s y := fun N s hs y => by
    simp only [G, raise_apply, constField]
    split_ifs <;> linarith
  have hnear : ∀ᶠ s in 𝓝 h, a ≤ s := (lt_mem_nhds (half_lt_self hh)).mono fun _ hs => hs.le
  obtain ⟨b, hb, hle⟩ := exists_covar_majorant hβ hplus hF ha
  -- the derivatives on finite cubes as sums over all sites
  let u : ℕ → ℝ → Site → ℝ := fun N s y =>
    if y ∈ cube N then covar β (G N s) F (fun σ => spin (σ y)) else 0
  have hu : ∀ N s, covar β (G N s) F (linearSum (cube N) fun _ => 1) = ∑' y, u N s y := by
    intro N s
    rw [covar_linearSum_right hβ hplus _ hF.continuous, tsum_eq_sum (s := cube N)
      fun y hy => by simp only [u, hy, ite_false]]
    exact Finset.sum_congr rfl fun y hy => by simp only [u, hy, ite_true, one_mul]
  have hub : ∀ N s, a ≤ s → ∀ y, |u N s y| ≤ b y := fun N s hs y => by
    by_cases hy : y ∈ cube N
    · simp only [u, hy, ite_true]
      exact hle _ (hGge N s hs) y
    · simp only [u, hy, ite_false, abs_zero]
      exact (abs_nonneg _).trans (hle _ (fun _ => hs) y)
  -- every single term converges, uniformly in the field
  have hterm : ∀ y, Tendsto (fun q : ℕ × ℝ => covar β (constField q.2) F (fun σ => spin (σ y))
      - u q.1 q.2 y) (atTop ×ˢ 𝓝 h) (𝓝 0) := fun y => by
    obtain ⟨ε, hε, hclose⟩ := exists_covar_close hβ hplus hF (isLocal_spin y)
    obtain ⟨N, hN⟩ := exists_cube_superset {y}
    refine squeeze_zero_norm' ?_ (hε.comp tendsto_fst)
    refine ((hclose.and (eventually_ge_atTop N)).prod_inl _).mono fun q hq => ?_
    have hy : y ∈ cube q.1 := hN q.1 hq.2 (Finset.mem_singleton_self y)
    simp only [u, hy, ite_true, Function.comp_apply]
    exact hq.1 _ _ fun z hz => (hGin q.1 q.2 z hz).symm
  have hsum : Tendsto (fun q : ℕ × ℝ => ∑' y, (covar β (constField q.2) F (fun σ => spin (σ y))
      - u q.1 q.2 y)) (atTop ×ˢ 𝓝 h) (𝓝 0) := by
    have h1 := tendsto_tsum_of_dominated_convergence (bound := fun y => b y + b y) (hb.add hb) hterm
      ((hnear.prod_inr atTop).mono fun q hq y => (abs_sub _ _).trans
        (add_le_add (hle _ (fun _ => hq) y) (hub q.1 q.2 hq y)))
    simpa using h1
  refine hasDerivAt_of_tendstoUniformlyOnFilter (l := atTop)
    (f := fun N s => stateExpect β (G N s) F)
    (f' := fun N s => covar β (G N s) F (linearSum (cube N) fun _ => 1))
    (g' := fun s => ∑' y, covar β (constField s) F fun σ => spin (σ y)) ?_ ?_ ?_
  · rw [Metric.tendstoUniformlyOnFilter_iff]
    intro δ hδ
    filter_upwards [Metric.tendsto_nhds.mp hsum δ hδ, hnear.prod_inr atTop] with q hq1 hq2
    have hs1 : Summable fun y => covar β (constField q.2) F fun σ => spin (σ y) :=
      Summable.of_norm_bounded hb fun y => hle _ (fun _ => hq2) y
    have hs2 : Summable (u q.1 q.2) := Summable.of_norm_bounded hb (hub q.1 q.2 hq2)
    rw [hs1.tsum_sub hs2, dist_zero_right] at hq1
    rw [hu, Real.dist_eq]
    exact hq1
  · exact Eventually.of_forall fun q =>
      (hasDerivAt_stateExpect_raise hβ hplus hF (constField a) (cube q.1) (q.2 - a)).comp_sub_const
        q.2 a
  · refine Eventually.of_forall fun s => tendsto_stateExpect hβ hplus _ (fun m => ?_) hF
    exact (eventually_ge_atTop m).mono fun N hN y hy => hGin N s y (cube_mono hN hy)

end State

end IsingMag

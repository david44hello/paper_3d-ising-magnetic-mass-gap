-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Symmetry
public import IsingMag.Lattice.Response

/-!
# The susceptibility

* `GHS.cov_le_rise`, `GHS.rise_le_cov`: by the inequality of Griffiths, Hurst and Sherman a spin
  mean is concave along every nonnegative direction of nonnegative fields, so its rise lies between
  the covariances at the end and at the start.
* `summable_pairCov`: the covariances `K_h(x)` are summable for `h > 0`.
* `rise_le_susceptibility`, `susceptibility_le_rise`: the magnetization `m` satisfies
  `m(h + e) - m(h) ≤ e ∑ K_h(x)` and `e ∑ K_h(x) ≤ m(h) - m(h - e)`.
* `tendsto_susceptibility`: `(b_R / s_R) ∑ K_h(x) → M p` for `h = 1 / s_R`.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingMag

/-! ### Concavity in finite volume -/

namespace GHS

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem gibbsMean_mul_linearSpin (J : V → V → ℝ) (g φ : V → ℝ) (F : (V → Bool) → ℝ) :
    gibbsMean J g (fun σ => F σ * linearSpin φ σ)
      = ∑ y, φ y * gibbsMean J g fun σ => F σ * spin (σ y) := by
  have h : (fun σ => F σ * linearSpin φ σ) = fun σ => ∑ y, φ y * (F σ * spin (σ y)) := by
    funext σ
    rw [linearSpin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h, gibbsMean_sum]
  exact Finset.sum_congr rfl fun y _ => gibbsMean_const_mul _ _ _ _

theorem gibbsMean_linearSpin (J : V → V → ℝ) (g φ : V → ℝ) :
    gibbsMean J g (linearSpin φ) = ∑ y, φ y * spinMean J g y := by
  have h := gibbsMean_mul_linearSpin J g φ fun _ => 1
  simp only [one_mul] at h
  exact h

/-- The derivative of a mean along a direction. -/
theorem hasDerivAt_gibbsMean_line (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g φ : V → ℝ)
    (F : (V → Bool) → ℝ) (s : ℝ) :
    HasDerivAt (fun s => gibbsMean J (fun v => g v + s * φ v) F)
      (gibbsMean J (fun v => g v + s * φ v) (fun σ => F σ * linearSpin φ σ)
        - gibbsMean J (fun v => g v + s * φ v) F
          * gibbsMean J (fun v => g v + s * φ v) (linearSpin φ)) s := by
  have h := hasDerivAt_pinMean J hJ g φ ∅ (fun _ => true) F s
  simp only [pinCov, pinMean_empty] at h
  exact h

/-- The covariance of a spin with a linear combination of spins. -/
noncomputable def lineCov (J : V → V → ℝ) (g φ : V → ℝ) (x : V) : ℝ :=
  gibbsMean J g (fun σ => spin (σ x) * linearSpin φ σ)
    - spinMean J g x * gibbsMean J g (linearSpin φ)

theorem hasDerivAt_lineCov (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g φ : V → ℝ) (x : V) (s : ℝ) :
    HasDerivAt (fun s => lineCov J (fun v => g v + s * φ v) φ x)
      (∑ y, ∑ z, φ y * φ z * (
        gibbsMean J (fun v => g v + s * φ v) (fun σ => spin (σ x) * spin (σ y) * spin (σ z))
          - gibbsMean J (fun v => g v + s * φ v) (fun σ => spin (σ x) * spin (σ y))
            * spinMean J (fun v => g v + s * φ v) z
          - gibbsMean J (fun v => g v + s * φ v) (fun σ => spin (σ x) * spin (σ z))
            * spinMean J (fun v => g v + s * φ v) y
          - gibbsMean J (fun v => g v + s * φ v) (fun σ => spin (σ y) * spin (σ z))
            * spinMean J (fun v => g v + s * φ v) x
          + 2 * spinMean J (fun v => g v + s * φ v) x * spinMean J (fun v => g v + s * φ v) y
            * spinMean J (fun v => g v + s * φ v) z)) s := by
  have h1 := hasDerivAt_gibbsMean_line J hJ g φ (fun σ => spin (σ x) * linearSpin φ σ) s
  have h2 := hasDerivAt_gibbsMean_line J hJ g φ (fun σ => spin (σ x)) s
  have h3 := hasDerivAt_gibbsMean_line J hJ g φ (linearSpin φ) s
  have hd := h1.sub (h2.mul h3)
  refine hd.congr_deriv ?_
  set k : V → ℝ := fun v => g v + s * φ v
  have e1 : gibbsMean J k (fun σ => spin (σ x) * linearSpin φ σ * linearSpin φ σ)
      = ∑ y, ∑ z, φ y * φ z * gibbsMean J k fun σ => spin (σ x) * spin (σ y) * spin (σ z) := by
    rw [gibbsMean_mul_linearSpin, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h4 : (fun σ : V → Bool => spin (σ x) * linearSpin φ σ * spin (σ z))
        = fun σ => (spin (σ x) * spin (σ z)) * linearSpin φ σ := by
      funext σ; ring
    rw [h4, gibbsMean_mul_linearSpin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h5 : (fun σ : V → Bool => spin (σ x) * spin (σ z) * spin (σ y))
        = fun σ => spin (σ x) * spin (σ y) * spin (σ z) := by
      funext σ; ring
    rw [h5]
    ring
  have e2 : gibbsMean J k (fun σ => linearSpin φ σ * linearSpin φ σ)
      = ∑ y, ∑ z, φ y * φ z * gibbsMean J k fun σ => spin (σ y) * spin (σ z) := by
    rw [gibbsMean_mul_linearSpin, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h4 : (fun σ : V → Bool => linearSpin φ σ * spin (σ z))
        = fun σ => spin (σ z) * linearSpin φ σ := by
      funext σ; ring
    rw [h4, gibbsMean_mul_linearSpin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h5 : (fun σ : V → Bool => spin (σ z) * spin (σ y))
        = fun σ => spin (σ y) * spin (σ z) := by
      funext σ; ring
    rw [h5]
    ring
  have e3 := gibbsMean_mul_linearSpin J k φ fun σ => spin (σ x)
  have e4 := gibbsMean_linearSpin J k φ
  have hprod : ∀ a b : V → ℝ, ∑ y, ∑ z, φ y * φ z * (a y * b z)
      = (∑ y, φ y * a y) * ∑ z, φ z * b z := fun a b => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  have e5 : ∑ y, ∑ z, φ y * φ z * (gibbsMean J k (fun σ => spin (σ x) * spin (σ y))
      * spinMean J k z) = gibbsMean J k (fun σ => spin (σ x) * linearSpin φ σ)
        * gibbsMean J k (linearSpin φ) := by
    rw [hprod, e3, e4]
  have e6 : ∑ y, ∑ z, φ y * φ z * (gibbsMean J k (fun σ => spin (σ x) * spin (σ z))
      * spinMean J k y) = gibbsMean J k (fun σ => spin (σ x) * linearSpin φ σ)
        * gibbsMean J k (linearSpin φ) := by
    rw [Finset.sum_comm, ← e5]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  have e7 : ∑ y, ∑ z, φ y * φ z * (gibbsMean J k (fun σ => spin (σ y) * spin (σ z))
      * spinMean J k x) = gibbsMean J k (fun σ => linearSpin φ σ * linearSpin φ σ)
        * spinMean J k x := by
    rw [e2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  have e8 : ∑ y, ∑ z, φ y * φ z * (2 * spinMean J k x * spinMean J k y * spinMean J k z)
      = 2 * spinMean J k x * (gibbsMean J k (linearSpin φ) * gibbsMean J k (linearSpin φ)) := by
    rw [e4, ← hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← e1, e5, e6, e7, e8]
  simp only [spinMean]
  ring

/-- The covariance with a nonnegative direction decreases along this direction. -/
theorem lineCov_antitoneOn (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) {g φ : V → ℝ} (hg : ∀ v, 0 ≤ g v)
    (hφ : ∀ v, 0 ≤ φ v) (x : V) :
    AntitoneOn (fun s : ℝ => lineCov J (fun v => g v + s * φ v) φ x) (Set.Ici 0) := by
  have hC := hasDerivAt_lineCov J hJ g φ x
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ => (hC t).continuousAt.continuousWithinAt)
    (fun t _ => (hC t).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [(hC t).deriv]
  have ht0 : 0 ≤ t := interior_subset ht
  refine Finset.sum_nonpos fun y _ => Finset.sum_nonpos fun z _ =>
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hφ y) (hφ z)) ?_
  exact third_cumulant_nonpos J hJ _ (fun v => add_nonneg (hg v) (mul_nonneg ht0 (hφ v))) x y z

theorem exists_rise_eq (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g φ : V → ℝ) (x : V) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, lineCov J (fun v => g v + s * φ v) φ x
      = spinMean J (fun v => g v + φ v) x - spinMean J g x := by
  obtain ⟨s, hs, h⟩ := exists_hasDerivAt_eq_slope
    (fun s => spinMean J (fun v => g v + s * φ v) x)
    (fun s => lineCov J (fun v => g v + s * φ v) φ x) one_pos
    (fun t _ => (hasDerivAt_gibbsMean_line J hJ g φ _ t).continuousAt.continuousWithinAt)
    fun t _ => hasDerivAt_gibbsMean_line J hJ g φ _ t
  refine ⟨s, hs, h.trans ?_⟩
  simp only [one_mul, zero_mul, add_zero, sub_zero, div_one]

theorem rise_le_cov (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) {g φ : V → ℝ} (hg : ∀ v, 0 ≤ g v)
    (hφ : ∀ v, 0 ≤ φ v) (x : V) :
    spinMean J (fun v => g v + φ v) x - spinMean J g x ≤ lineCov J g φ x := by
  obtain ⟨s, hs, h⟩ := exists_rise_eq J hJ g φ x
  have h1 := lineCov_antitoneOn J hJ hg hφ x (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hs.1.le) hs.1.le
  simp only [zero_mul, add_zero] at h1
  rw [← h]
  exact h1

theorem cov_le_rise (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) {g φ : V → ℝ} (hg : ∀ v, 0 ≤ g v)
    (hφ : ∀ v, 0 ≤ φ v) (x : V) :
    lineCov J (fun v => g v + φ v) φ x ≤ spinMean J (fun v => g v + φ v) x - spinMean J g x := by
  obtain ⟨s, hs, h⟩ := exists_rise_eq J hJ g φ x
  have h1 := lineCov_antitoneOn J hJ hg hφ x (Set.mem_Ici.mpr hs.1.le)
    (Set.mem_Ici.mpr zero_le_one) hs.2.le
  simp only [one_mul] at h1
  rw [← h]
  exact h1

end GHS

/-! ### Boxes -/

variable {β : ℝ}

theorem boxCov_eq_lineCov (β : ℝ) {Λ Q : Finset Site} (hQ : Q ⊆ Λ) (g : Site → ℝ) (e : ℝ)
    {x : Site} (hx : x ∈ Λ) :
    boxCov β Λ g (fun σ => spin (σ x)) (linearSum Q fun _ => e)
      = GHS.lineCov (fun u v : Λ => coupling β u v) (fun u : Λ => g u)
        (fun v : Λ => e * if (v : Site) ∈ Q then 1 else 0) ⟨x, hx⟩ := by
  classical
  have h1 : ∀ σ : Λ → Bool, linearSum Q (fun _ => e) (extend Λ σ)
      = linearSpin (fun v : Λ => e * if (v : Site) ∈ Q then 1 else 0) σ := fun σ => by
    rw [← linearSpin_indicator Λ Q hQ e σ]
  have h2 : ∀ σ : Λ → Bool, extend Λ σ x = σ ⟨x, hx⟩ := fun σ => by
    simp only [extend, hx, dite_true]
  simp only [boxCov, boxExpect, GHS.lineCov, spinMean, h1, h2]

theorem raise_apply (g : Site → ℝ) (Q : Finset Site) (e : ℝ) (x : Site) :
    raise g Q e x = g x + e * if x ∈ Q then 1 else 0 := by
  unfold raise
  split_ifs <;> rfl

/-- The rise of a spin mean in a box when the field is raised on `Q`. -/
theorem box_rise (hβ : 0 ≤ β) {Λ Q : Finset Site} (hQ : Q ⊆ Λ) {g : Site → ℝ} (hg : ∀ x, 0 ≤ g x)
    {e : ℝ} (he : 0 ≤ e) {x : Site} (hx : x ∈ Λ) :
    boxCov β Λ (raise g Q e) (fun σ => spin (σ x)) (linearSum Q fun _ => e)
        ≤ boxMean β Λ (raise g Q e) x - boxMean β Λ g x ∧
      boxMean β Λ (raise g Q e) x - boxMean β Λ g x
        ≤ boxCov β Λ g (fun σ => spin (σ x)) (linearSum Q fun _ => e) := by
  have hφ : ∀ v : Λ, 0 ≤ e * if (v : Site) ∈ Q then (1 : ℝ) else 0 := fun v =>
    mul_nonneg he (by split_ifs <;> norm_num)
  have hJ : ∀ u v : Λ, 0 ≤ coupling β u v := fun u v => coupling_nonneg hβ _ _
  have hr : (fun u : Λ => raise g Q e u) = fun u : Λ => g u + e * if (u : Site) ∈ Q then 1 else 0 :=
    funext fun u => raise_apply g Q e u
  rw [boxCov_eq_lineCov β hQ _ e hx, boxCov_eq_lineCov β hQ _ e hx, boxMean_of_mem β _ hx,
    boxMean_of_mem β _ hx, hr]
  exact ⟨GHS.cov_le_rise _ hJ (fun v => hg v) hφ _, GHS.rise_le_cov _ hJ (fun v => hg v) hφ _⟩

/-! ### Infinite volume -/

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

theorem covar_spin_linearSum (h e : ℝ) (Q : Finset Site) :
    covar β (constField h) (fun σ => spin (σ 0)) (linearSum Q fun _ => e)
      = e * ∑ x ∈ Q, pairCov β h x := by
  rw [covar_linearSum_right hβ hplus _ (continuous_spin_apply 0), Finset.mul_sum]
  rfl

theorem summable_pairCov {h : ℝ} (hh : 0 < h) : Summable (pairCov β h) :=
  summable_of_sum_le (pairCov_nonneg hβ hplus h) fun Q => sum_covar_le hβ hplus hh 0 Q

theorem tendsto_boxCov_linearSum (h e : ℝ) (Q : Finset Site) :
    Tendsto (fun n => boxCov β (cube n) (constField h) (fun σ => spin (σ 0))
      (linearSum Q fun _ => e)) atTop (𝓝 (e * ∑ x ∈ Q, pairCov β h x)) := by
  rw [← covar_spin_linearSum hβ hplus]
  exact tendsto_boxCov_cube hβ hplus _ (continuous_spin_apply 0)
    (isLocal_of_dependsOn (dependsOn_linearSum Q _)).continuous

/-- The rise of the magnetization is at most the susceptibility times the rise of the field. -/
theorem rise_le_susceptibility {h e : ℝ} (hh : 0 < h) (he : 0 ≤ e) :
    magnetization β (h + e) - magnetization β h ≤ e * ∑' x, pairCov β h x := by
  -- the field is raised on a finite set
  have hfin : ∀ Q : Finset Site, stateExpect β (raise (constField h) Q e) (fun σ => spin (σ 0))
      - magnetization β h ≤ e * ∑' x, pairCov β h x := fun Q => by
    have h1 := (tendsto_boxExpect_cube hβ hplus (raise (constField h) Q e)
      (continuous_spin_apply 0)).sub (tendsto_boxMean_const hβ hplus h 0)
    refine (le_of_tendsto_of_tendsto h1 (tendsto_boxCov_linearSum hβ hplus h e Q) ?_).trans
      (mul_le_mul_of_nonneg_left ((summable_pairCov hβ hplus hh).sum_le_tsum Q
        fun x _ => pairCov_nonneg hβ hplus h x) he)
    obtain ⟨N, hN⟩ := exists_cube_superset Q
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (box_rise hβ (hN n hn) (fun _ => hh.le) he (zero_mem_cube n)).2
  have hlim : Tendsto (fun k => stateExpect β (raise (constField h) (cube k) e)
      fun σ => spin (σ 0)) atTop (𝓝 (stateExpect β (constField (h + e)) fun σ => spin (σ 0))) :=
    tendsto_stateExpect hβ hplus _ (fun m => (eventually_ge_atTop m).mono fun k hk y hy => by
      rw [raise_apply, ite_eq_left (cube_mono hk hy), mul_one]) (isLocal_spin 0)
  rw [stateExpect_spin hβ hplus] at hlim
  exact le_of_tendsto' (hlim.sub_const _) fun k => hfin (cube k)

/-- The susceptibility times the rise of the field is at most the rise of the magnetization up to
this field. -/
theorem susceptibility_le_rise {h e : ℝ} (he : 0 < e) (heh : e ≤ h) :
    e * ∑' x, pairCov β h x ≤ magnetization β h - magnetization β (h - e) := by
  have hh : 0 < h := he.trans_le heh
  rw [← le_div_iff₀' he]
  refine (summable_pairCov hβ hplus hh).tsum_le_of_sum_le fun Q => ?_
  rw [le_div_iff₀' he]
  refine le_of_tendsto_of_tendsto (tendsto_boxCov_linearSum hβ hplus h e Q)
    ((tendsto_boxMean_const hβ hplus h 0).sub (tendsto_boxMean_const hβ hplus (h - e) 0)) ?_
  obtain ⟨N, hN⟩ := exists_cube_superset Q
  filter_upwards [eventually_ge_atTop N] with n hn
  -- the field `h`, lowered by `e` on `Q`
  set g : Site → ℝ := raise (constField h) Q (-e) with hg
  have hg1 : ∀ x, h - e ≤ g x := fun x => by
    rw [hg, raise_apply]
    split_ifs <;> simp only [constField] <;> linarith
  have hraise : raise g Q e = constField h := by
    funext x
    rw [raise_apply, hg, raise_apply]
    ring
  have h1 := (box_rise hβ (hN n hn) (fun x => (sub_nonneg.mpr heh).trans (hg1 x)) he.le
    (zero_mem_cube n)).1
  rw [hraise] at h1
  have h2 := boxMean_mono hβ (cube n) (g := fun _ => h - e) (k := g) (fun y _ => hg1 y)
    (zero_mem_cube n)
  exact h1.trans (by linarith)

end State

/-! ### The magnetic scale -/

/-- The magnetization at the magnetic scale and the susceptibility. -/
theorem tendsto_susceptibility {Δ : ℝ} (hβ : 0 ≤ β) (hmom : ZeroFieldMoments (stateCorr β) Δ)
    (hplusb : PlusBoundaryBound (stateCorr β) (plusMean β)) :
    ∃ M : ℝ, 0 < M ∧
      Tendsto (fun R => bScale (blockScale (stateCorr β)) R
        * magnetization β (1 / blockScale (stateCorr β) R)) atTop (𝓝 M) ∧
      Tendsto (fun R => bScale (blockScale (stateCorr β)) R / blockScale (stateCorr β) R
        * ∑' x, pairCov β (1 / blockScale (stateCorr β) R) x) atTop (𝓝 (M * pExp Δ)) := by
  have hplus := tendsto_plusMean hβ hmom hplusb
  obtain ⟨P, m, μ, M, hM, -, hm, -, hall, -⟩ := equation_of_state_at hβ Δ hmom hplusb
  have hmag : ∀ h, m h = magnetization β h := fun h =>
    tendsto_nhds_unique (hm h (fun _ _ => 0) fun _ _ => by simp)
      (tendsto_magnetization dingSongSunComparison hβ hplus h fun _ _ => 0)
  set s := blockScale (stateCorr β) with hs
  have hlim : ∀ t : ℝ, 0 < t → Tendsto (fun R => bScale s R * magnetization β (t / s R)) atTop
      (𝓝 (M * t ^ pExp Δ)) := fun t ht => by
    have h := (hall 0).1
    simp only [iteratedDeriv_zero, hmag] at h
    exact h.tendsto_at (Set.mem_Ioi.mpr ht)
  have hone := hlim 1 one_pos
  rw [Real.one_rpow, mul_one] at hone
  refine ⟨M, hM, hone, ?_⟩
  -- the difference quotients of the limit
  have hder : HasDerivAt (fun t : ℝ => M * t ^ pExp Δ) (M * pExp Δ) 1 := by
    have h := (Real.hasDerivAt_rpow_const (x := 1) (p := pExp Δ) (Or.inl one_ne_zero)).const_mul M
    simpa only [Real.one_rpow, mul_one] using h
  have hquot : ∀ δ : ℝ, 0 < 1 + δ → Tendsto (fun R => δ⁻¹
      * (bScale s R * magnetization β ((1 + δ) / s R) - bScale s R * magnetization β (1 / s R)))
      atTop (𝓝 (δ⁻¹ • (M * (1 + δ) ^ pExp Δ - M * (1 : ℝ) ^ pExp Δ))) := fun δ hδ => by
    rw [Real.one_rpow, mul_one, smul_eq_mul]
    exact ((hlim _ hδ).sub hone).const_mul _
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨δ, hδa, hδ⟩ := ((hder.tendsto_slope_zero_right.eventually_const_lt ha).and
      self_mem_nhdsWithin).exists
    have hδ0 : 0 < δ := hδ
    filter_upwards [(hquot δ (by linarith)).eventually_const_lt hδa, eventually_ge_atTop 1]
      with R hR hR1
    have hsR : 0 < s R := blockScale_pos hβ hR1
    have hb : 0 < bScale s R := bScale_pos hβ hR1
    refine hR.trans_le ?_
    have h1 := rise_le_susceptibility hβ hplus (one_div_pos.mpr hsR) (div_pos hδ0 hsR).le
    rw [← add_div] at h1
    rw [inv_mul_le_iff₀ hδ0, ← mul_sub]
    calc _ ≤ bScale s R * (δ / s R * ∑' x, pairCov β (1 / s R) x) :=
          mul_le_mul_of_nonneg_left h1 hb.le
      _ = _ := by ring
  · obtain ⟨δ, ⟨hδa, hδ1⟩, hδ⟩ := (((hder.tendsto_slope_zero_left.eventually_lt_const ha).and
      (nhdsWithin_le_nhds (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)))).and
      self_mem_nhdsWithin).exists
    have hδ0 : δ < 0 := hδ
    filter_upwards [(hquot δ (by linarith)).eventually_lt_const hδa, eventually_ge_atTop 1]
      with R hR hR1
    have hsR : 0 < s R := blockScale_pos hβ hR1
    have hb : 0 < bScale s R := bScale_pos hβ hR1
    refine lt_of_le_of_lt ?_ hR
    have h1 := susceptibility_le_rise hβ hplus (h := 1 / s R) (div_pos (neg_pos.mpr hδ0) hsR)
      (div_le_div_of_nonneg_right (by linarith) hsR.le)
    rw [← sub_div, sub_neg_eq_add] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hb.le
    have h3 : δ⁻¹ * (bScale s R * magnetization β ((1 + δ) / s R)
        - bScale s R * magnetization β (1 / s R))
        = (-δ)⁻¹
          * (bScale s R * (magnetization β (1 / s R) - magnetization β ((1 + δ) / s R))) := by
      rw [inv_neg]
      ring
    rw [h3, le_inv_mul_iff₀ (neg_pos.mpr hδ0)]
    refine le_trans (le_of_eq ?_) h2
    ring

end IsingMag

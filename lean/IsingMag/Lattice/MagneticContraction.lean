-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Contraction

/-!
# Lemma 3.2: the choice of the scales

For a magnetic scale `N ≥ H ^ s` the shell has radius of order `L = H ^ (s m) N`, and its patches
have radius `d = N / H ^ s`.  For the finitely many smaller `N` one large `L` with patches of one
site is used.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β ε K : ℝ}

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (hA : AvgBounds β ε K)

include hβ hA

/-- The decay of the averages between two scales. -/
theorem avg_mul_le {r L : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L) :
    avg β L * L ≤ K * r * avg β r * ((r : ℝ) / L) ^ ε := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hr.trans hrL
  have h1 := hA.decay r L hr hrL
  rw [Real.rpow_add (by positivity), Real.rpow_one] at h1
  calc avg β L * L ≤ K * ((r : ℝ) / L * ((r : ℝ) / L) ^ ε) * avg β r * L :=
        mul_le_mul_of_nonneg_right h1 hL0.le
    _ = _ := by field_simp

/-- The averages at the three scales `d ≤ N ≤ L` with `L = Q ^ m N` and `N ≤ 2 Q d`. -/
theorem three_scales_le {Q : ℝ} (hQ : 1 ≤ Q) {m d N L : ℕ} (hm : 2 ≤ m * ε) (hd : 1 ≤ d)
    (hdN : d * Q ≤ N) (hNd : N ≤ 2 * Q * d) (hL : (L : ℝ) = Q ^ m * N) :
    avg β L * L * ((N : ℝ) ^ 3 * avg β N)
      ≤ (2 * K ^ 2 * (Q⁻¹) ^ ε * (avg β d * d ^ 2)) ^ 2 := by
  have hK := hA.K_pos hβ
  have hK1 := hA.one_le
  have hε := hA.eps_pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hQ0 : 0 < Q := by linarith
  have hdN' : d ≤ N := by
    have : (d : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have hN : 1 ≤ N := hd.trans hdN'
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNL : N ≤ L := by
    have h1 : (1 : ℝ) ≤ Q ^ m := one_le_pow₀ hQ
    have : (N : ℝ) ≤ L := by rw [hL]; nlinarith
    exact_mod_cast this
  have hAd := avg_pos hβ hd
  have hAN := avg_pos hβ hN
  have hAL := avg_pos hβ (hN.trans hNL)
  set ρ : ℝ := (Q⁻¹) ^ ε with hρ
  have hρ0 : 0 < ρ := by positivity
  have h1 := avg_mul_le hβ hA hN hNL
  have h2 := avg_mul_le hβ hA hd hdN'
  have h3 : ((N : ℝ) / L) ^ ε ≤ (Q⁻¹) ^ 2 := by
    have : (N : ℝ) / L = (Q⁻¹) ^ m := by rw [hL, inv_pow]; field_simp
    rw [this, ← Real.rpow_natCast (Q⁻¹) m, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (Q⁻¹) 2]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (inv_le_one_of_one_le₀ hQ)
      (by push_cast; exact hm)
  have h4 : ((d : ℝ) / N) ^ ε ≤ ρ := by
    refine Real.rpow_le_rpow (by positivity) ?_ hε.le
    rw [div_le_iff₀ hN0, inv_mul_eq_div, le_div_iff₀ hQ0]
    exact hdN
  have h5 : avg β L * L ≤ K * N * avg β N * (Q⁻¹) ^ 2 :=
    h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h6 : avg β N * N ≤ K * d * avg β d * ρ :=
    h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have h7 : (N : ℝ) * Q⁻¹ ≤ 2 * d := by
    rw [← div_eq_mul_inv, div_le_iff₀ hQ0]; linarith
  calc avg β L * L * ((N : ℝ) ^ 3 * avg β N)
      ≤ K * N * avg β N * (Q⁻¹) ^ 2 * ((N : ℝ) ^ 3 * avg β N) :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = K * (avg β N * N) ^ 2 * (N * Q⁻¹) ^ 2 := by ring
    _ ≤ K * (K * d * avg β d * ρ) ^ 2 * (2 * d) ^ 2 := by gcongr
    _ = K ^ 3 * (2 * ρ * (avg β d * d ^ 2)) ^ 2 := by ring
    _ ≤ K ^ 4 * (2 * ρ * (avg β d * d ^ 2)) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_right₀ hK1 (by norm_num)
    _ = _ := by ring

/-- The field is weak at all scales `r` with `H ^ s₀ r ≤ N`. -/
theorem field_scale_le {h Θ κ : ℝ} {N H s₀ r : ℕ} (hH1 : (1 : ℝ) < H) (hκ : 0 < κ)
    (hs₀ : K * Θ ≤ (H : ℝ) ^ s₀ * κ) (hN : 1 ≤ N) (hr1 : 1 ≤ r) (hrs : (H : ℝ) ^ s₀ * r ≤ N)
    (hw : WeakField β h N Θ) : h ^ 2 * ((r : ℝ) ^ 6 * avg β r) ≤ κ := by
  have hK := hA.K_pos hβ
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hAN := avg_pos hβ hN
  have hHs1 : (1 : ℝ) ≤ (H : ℝ) ^ s₀ := one_le_pow₀ hH1.le
  have hrN' : (r : ℝ) ≤ N := by nlinarith
  have hrN : r ≤ N := by exact_mod_cast hrN'
  have hg := hA.growth r N hr1 hrN
  have hq1 : 1 ≤ (N : ℝ) / r := by rw [le_div_iff₀ hr0, one_mul]; exact hrN'
  have hg2 : ((N : ℝ) / r) ^ (3 / 2 : ℝ) ≤ ((N : ℝ) / r) ^ 2 := by
    calc _ ≤ ((N : ℝ) / r) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
      _ = _ := by norm_cast
  have h1 : (r : ℝ) ^ 6 * avg β r ≤ K * (r / N) * ((N : ℝ) ^ 6 * avg β N) := by
    calc (r : ℝ) ^ 6 * avg β r ≤ (r : ℝ) ^ 6 * (K * ((N : ℝ) / r) ^ 2 * avg β N) := by
          refine mul_le_mul_of_nonneg_left (hg.trans ?_) (by positivity)
          gcongr
      _ = K * (r / N) * ((r : ℝ) ^ 3 * (N : ℝ) ^ 3 * avg β N) := by field_simp
      _ ≤ K * (r / N) * ((N : ℝ) ^ 3 * (N : ℝ) ^ 3 * avg β N) := by gcongr
      _ = _ := by ring
  calc h ^ 2 * ((r : ℝ) ^ 6 * avg β r)
      ≤ h ^ 2 * (K * (r / N) * ((N : ℝ) ^ 6 * avg β N)) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg h)
    _ = K * (r / N) * (h ^ 2 * ((N : ℝ) ^ 6 * avg β N)) := by ring
    _ ≤ K * (r / N) * Θ := mul_le_mul_of_nonneg_left hw.small (by positivity)
    _ = K * Θ * r / N := by ring
    _ ≤ κ := by
        rw [div_le_iff₀ hN0]
        calc K * Θ * r ≤ (H : ℝ) ^ s₀ * κ * r := mul_le_mul_of_nonneg_right hs₀ hr0.le
          _ = κ * ((H : ℝ) ^ s₀ * r) := by ring
          _ ≤ κ * N := mul_le_mul_of_nonneg_left hrs hκ.le

/-- The ranges at the last scale. -/
theorem last_scale_le {Q δ : ℝ} {H s s₀ j J m d N L : ℕ} (hH0 : (0 : ℝ) < H)
    (hQ : Q = (H : ℝ) ^ s) (hJ : J = 3 * (m + 1) + 1) (hδ : δ = ((H : ℝ) ^ J)⁻¹)
    (hsj : s = s₀ + j) (hd1 : 1 ≤ d) (hdL : d ≤ L) (hNd : (N : ℝ) ≤ 2 * Q * d)
    (hLreal : (L : ℝ) = Q ^ m * N) :
    √(avg β L / avg β d) * ((L + 1) * (16 * (L : ℝ) / d) ^ 3 * δ ^ j / (L + 1))
      ≤ K * 32 ^ 3 * (H : ℝ) ^ (J * s₀) * ((H : ℝ)⁻¹) ^ s := by
  have hK := hA.K_pos hβ
  have hK1 := hA.one_le
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hAd := avg_pos hβ hd1
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have h1 : √(avg β L / avg β d) ≤ K := by
    refine Real.sqrt_le_iff.mpr ⟨hK.le, ?_⟩
    rw [div_le_iff₀ hAd]
    exact (hA.avg_le hβ hd1 hdL).trans (mul_le_mul_of_nonneg_right (by nlinarith) hAd.le)
  have h2 : (16 * (L : ℝ) / d) ≤ 32 * Q ^ (m + 1) := by
    rw [div_le_iff₀ hd0, hLreal]
    calc 16 * (Q ^ m * N) ≤ 16 * (Q ^ m * (2 * Q * d)) := by gcongr
      _ = _ := by ring
  have h3 : (L + 1) * (16 * (L : ℝ) / d) ^ 3 * δ ^ j / (L + 1) = (16 * (L : ℝ) / d) ^ 3 * δ ^ j := by
    have : (L : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have h4 : (32 * Q ^ (m + 1)) ^ 3 * δ ^ j = 32 ^ 3 * (H : ℝ) ^ (J * s₀) * ((H : ℝ)⁻¹) ^ s := by
    have e1 : (Q ^ (m + 1)) ^ 3 = (H : ℝ) ^ (s * (3 * (m + 1))) := by
      rw [hQ, ← pow_mul, ← pow_mul]; congr 1; ring
    have e2 : δ ^ j = ((H : ℝ) ^ (J * j))⁻¹ := by rw [hδ, inv_pow, ← pow_mul]
    have e3 : (H : ℝ) ^ (J * s₀) * (H : ℝ) ^ (J * j) = (H : ℝ) ^ (s * (3 * (m + 1))) * (H : ℝ) ^ s := by
      rw [← pow_add, ← pow_add]; congr 1; rw [hsj, hJ]; ring
    rw [mul_pow, e1, e2, inv_pow]
    field_simp
    linear_combination (-1 : ℝ) * e3
  rw [h3]
  calc √(avg β L / avg β d) * ((16 * (L : ℝ) / d) ^ 3 * δ ^ j)
      ≤ K * ((32 * Q ^ (m + 1)) ^ 3 * δ ^ j) := by gcongr
    _ = _ := by rw [h4]; ring

/-- The covariances at all scales. -/
theorem covariance_scales_le {Q M Θ : ℝ} (hQ1 : 1 ≤ Q) (hM : 0 ≤ M) (hΘ : 0 < Θ) {m d N L : ℕ}
    (hm : 2 ≤ m * ε) (hd1 : 1 ≤ d) (hN : 1 ≤ N) (hL1 : 1 ≤ L) (hdN : d * Q ≤ N)
    (hNd : (N : ℝ) ≤ 2 * Q * d) (hLreal : (L : ℝ) = Q ^ m * N) :
    √(avg β L / avg β d) * (M * (48 * K / ((d : ℝ) ^ 2 * √(avg β d)))
        * √(1331 * Θ * ((L : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N))) / (L + 1))
      ≤ M * (48 * K) * √(1331 * Θ) * (2 * K ^ 2) * (Q⁻¹) ^ ε := by
  have hK := hA.K_pos hβ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hAd := avg_pos hβ hd1
  have hAN := avg_pos hβ hN
  have hAL := avg_pos hβ hL1
  have h1 := three_scales_le hβ hA hQ1 hm hd1 hdN hNd hLreal
  have hQ0 : 0 < Q := by linarith
  set ρ := (Q⁻¹) ^ ε with hρ
  have hρ0 : 0 < ρ := by positivity
  have h2 : √(avg β L * L * ((N : ℝ) ^ 3 * avg β N)) ≤ 2 * K ^ 2 * ρ * (avg β d * d ^ 2) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
  have h3 : √(avg β L / avg β d) * √((L : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N))
      = √(avg β L * L * ((N : ℝ) ^ 3 * avg β N)) * L / √(avg β d) := by
    rw [← Real.sqrt_mul (by positivity), eq_div_iff (Real.sqrt_pos.mpr hAd).ne',
      ← Real.sqrt_mul (by positivity)]
    have : avg β L / avg β d * ((L : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N)) * avg β d
        = avg β L * L * ((N : ℝ) ^ 3 * avg β N) * (L : ℝ) ^ 2 := by field_simp
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hL0.le]
  have hsd := Real.sqrt_pos.mpr hAd
  have hsq : √(avg β d) * √(avg β d) = avg β d := Real.mul_self_sqrt hAd.le
  rw [Real.sqrt_mul (by positivity : 0 ≤ 1331 * Θ), mul_div_assoc', div_le_iff₀ (by positivity)]
  calc √(avg β L / avg β d) * (M * (48 * K / ((d : ℝ) ^ 2 * √(avg β d)))
          * (√(1331 * Θ) * √((L : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N))))
      = M * (48 * K) * √(1331 * Θ) * (√(avg β L / avg β d)
          * √((L : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N))) / ((d : ℝ) ^ 2 * √(avg β d)) := by ring
    _ = M * (48 * K) * √(1331 * Θ) * (√(avg β L * L * ((N : ℝ) ^ 3 * avg β N)) * L)
          / ((d : ℝ) ^ 2 * avg β d) := by
        rw [h3, (by rw [mul_assoc, hsq] : (d : ℝ) ^ 2 * avg β d
          = (d : ℝ) ^ 2 * √(avg β d) * √(avg β d))]
        field_simp
    _ ≤ M * (48 * K) * √(1331 * Θ) * (2 * K ^ 2 * ρ * (avg β d * d ^ 2) * L)
          / ((d : ℝ) ^ 2 * avg β d) := by gcongr
    _ = M * (48 * K) * √(1331 * Θ) * (2 * K ^ 2) * ρ * L := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

include hplus

/-- (3.4), averaged over the radii of the shells. -/
theorem stateRange_le_average {K₀ C c : ℝ} (hC : 0 < C) (hshell : ShellOdds β K₀ C)
    (hfar : FarOdds β c) (h : ℝ) {x : Site} {a L d : ℕ} (ha : 1 ≤ a) (haL : a ≤ L) (hd : 1 ≤ d)
    (hdL : K₀ * d < L) (hdL' : d ≤ L) {B : Finset Site}
    (hB : B ⊆ closedCube x a) {F : (Site → Bool) → ℝ} (hF : IsLocal F) (hmono : Monotone F)
    (hdep : DependsOn F ((closedCube x (8 * L) : Finset Site) : Set Site)ᶜ) {X : ℝ}
    (hX : ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v,
        stateRange β (constField h) (patch x d v k) F
      ≤ X * stateRange β (constField h) (closedCube x (8 * L)) F) :
    stateRange β (constField h) B F
      ≤ 2 * Real.exp c * Real.exp (C * K) * C * (√(avg β L / avg β d) * (X / (L + 1)))
        * √(avg β L / avg β a) * stateRange β (constField h) (closedCube x (8 * L)) F := by
  have hL : 1 ≤ L := ha.trans haL
  have hAa := avg_pos hβ ha
  have hAd := avg_pos hβ hd
  have hAL := avg_pos hβ hL
  set E := 2 * Real.exp c * Real.exp (C * K) * C with hE
  have hE0 : 0 < E := by positivity
  set q := avg β L / √(avg β a * avg β d) with hq
  have hq0 : 0 < q := by positivity
  have hsum : ∑ v ∈ Icc (3 * L) (4 * L), stateRange β (constField h) B F
      ≤ ∑ v ∈ Icc (3 * L) (4 * L), E * q * ∑ k ∈ shellKeys x d v,
          stateRange β (constField h) (patch x d v k) F :=
    Finset.sum_le_sum fun v hv => stateRange_le_shell hβ hplus hA hC hshell hfar h ha haL hd hdL
      hdL' (mem_Icc.mp hv).1 (mem_Icc.mp hv).2 hB hF hmono hdep
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, (by omega : 4 * L + 1 - 3 * L = L + 1),
    ← Finset.mul_sum] at hsum
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hqs : q = √(avg β L / avg β d) * √(avg β L / avg β a) := by
    rw [← Real.sqrt_mul (by positivity), hq, div_mul_div_comm, Real.sqrt_div (by positivity),
      Real.sqrt_mul_self hAL.le, mul_comm (avg β d)]
  push_cast at hsum'
  rw [mul_comm, ← le_div_iff₀ hL1] at hsum'
  refine hsum'.trans (le_of_eq ?_)
  rw [hqs]
  field_simp

/-- The case of finitely many magnetic scales `N ≤ N₁`: patches of one site on a large shell. -/
theorem contraction_small {K₀ C c C₄ Θ η : ℝ} (hC : 0 < C) (hshell : ShellOdds β K₀ C)
    (hfar : FarOdds β c) (hC₄ : 0 < C₄) (hΘ : 0 < Θ)
    (hsingle : ∀ h, 0 ≤ h → h ≤ √Θ → ∀ (y : Site) (F : (Site → Bool) → ℝ), Continuous F →
      Monotone F → stateRange β (constField h) {y} F
        ≤ C₄ * covar β (constField h) F fun σ => spin (σ y))
    {E : ℝ} (hE : E = 2 * Real.exp c * Real.exp (C * K) * C) (hE0 : 0 < E) {N N₁ L₀ : ℕ}
    (hN : 1 ≤ N) (hsmallN : N ≤ N₁) (hL₀1 : 1 ≤ L₀) (hL₀K : K₀ < (L₀ : ℝ))
    (hL₀η : E * (C₄ * 648 * √(1331 * Θ))
      * √(K ^ 2 * (N₁ : ℝ) ^ 3 * avg β 1 * ((1 : ℝ) / L₀) ^ ε) ≤ η)
    {h : ℝ} (hw : WeakField β h N Θ) (x : Site) {a : ℕ} {B : Finset Site}
    {F : (Site → Bool) → ℝ} (ha : 1 ≤ a) (haL : a ≤ L₀) (hB : B ⊆ closedCube x a) (hF : IsLocal F)
    (hmono : Monotone F) (hdep : DependsOn F ((closedCube x (8 * L₀) : Finset Site) : Set Site)ᶜ) :
    stateRange β (constField h) B F
      ≤ η * √(avg β L₀ / avg β a) * stateRange β (constField h) (closedCube x (8 * L₀)) F := by
  have hK := hA.K_pos hβ
  have hε := hA.eps_pos
  have hA1 := avg_pos hβ le_rfl
  have hAN := avg_pos hβ hN
  have hAL := avg_pos hβ hL₀1
  have hL₀0 : (0 : ℝ) < L₀ := by exact_mod_cast hL₀1
  have hhle : h ≤ √Θ := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hw.small)
    refine le_mul_of_one_le_right (sq_nonneg h) ?_
    have h1 := one_le_chi hβ N
    rw [chi_eq β hN] at h1
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hN)
    calc (1 : ℝ) ≤ (N : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N) := one_le_mul_of_one_le_of_one_le h2 h1
      _ = _ := by ring
  set D := stateRange β (constField h) (closedCube x (8 * L₀)) F with hD
  have hD0 : 0 ≤ D := stateRange_nonneg hβ hplus _ _ hF.continuous hmono
  have hcov := covar_sum_cube_le hβ hplus hA hL₀1 hw x hF hmono
  have hpatches := sum_covar_patches_le hβ hplus hA (constField h) x (L := L₀) (d := 1) (r := 1)
    le_rfl le_rfl hL₀1 hF.continuous hmono
  have hone : ∀ v ∈ Icc (3 * L₀) (4 * L₀), ∀ k ∈ shellKeys x 1 v,
      stateRange β (constField h) (patch x 1 v k) F
        ≤ C₄ * (27 * √(avg β 1)) * covar β (constField h) F
          (blockSpin (closedCube (patchCentre x 1 v k) 1) (avg β 1)) := by
    intro v _ k hk
    set z := patchCentre x 1 v k with hz
    have hsub : patch x 1 v k ⊆ {z} := by
      intro y hy
      have hzm := patchCentre_mem hk
      rw [← hz] at hzm
      simp only [patch, mem_filter] at hy hzm
      rw [mem_singleton]
      funext i
      have h1 := congrFun (hy.2.trans hzm.2.symm) i
      simp only [cellKey, Nat.cast_one, Int.ediv_one] at h1
      linarith
    refine (stateRange_mono hβ hplus _ hsub hF.continuous hmono).trans
      ((hsingle h hw.pos.le hhle z F hF.continuous hmono).trans ?_)
    rw [mul_assoc C₄]
    refine mul_le_mul_of_nonneg_left ?_ hC₄.le
    rw [covar_blockSpin hβ hplus hA _ hF.continuous, card_closedCube, ← mul_assoc]
    have h2 : 27 * √(avg β 1) * ((((2 * 1 + 1) ^ 3 : ℕ) : ℝ) * √(avg β 1))⁻¹ = 1 := by
      have := (Real.sqrt_pos.mpr hA1).ne'
      push_cast
      field_simp <;> norm_num
    rw [h2, one_mul]
    exact Finset.single_le_sum (f := fun y => covar β (constField h) F fun σ => spin (σ y))
      (fun y _ => covar_spin_nonneg hβ hplus hA _ hF.continuous hmono y)
      (self_mem_closedCube z 1)
  have hX : ∑ v ∈ Icc (3 * L₀) (4 * L₀), ∑ k ∈ shellKeys x 1 v,
        stateRange β (constField h) (patch x 1 v k) F
      ≤ C₄ * 648 * √(1331 * Θ * ((L₀ : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N))) * D := by
    refine (Finset.sum_le_sum fun v hv => Finset.sum_le_sum (hone v hv)).trans ?_
    simp only [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hpatches (by positivity)).trans ?_
    have h3 : C₄ * (27 * √(avg β 1)) * (24 * ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) ^ 3 * √(avg β 1)))
        = C₄ * 648 := by
      have := (Real.sqrt_pos.mpr hA1).ne'
      push_cast
      field_simp <;> norm_num
    rw [← mul_assoc, h3, mul_assoc (C₄ * 648)]
    exact mul_le_mul_of_nonneg_left (hcov.trans (le_of_eq (mul_comm _ _))) (by positivity)
  refine (stateRange_le_average hβ hplus hA hC hshell hfar h ha haL le_rfl
    (by simpa using hL₀K) hL₀1 hB hF hmono hdep hX).trans ?_
  rw [← hE]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans ?_ hL₀η)
    (Real.sqrt_nonneg _)) hD0
  rw [mul_assoc E]
  refine mul_le_mul_of_nonneg_left ?_ hE0.le
  rw [Real.sqrt_mul (by positivity : 0 ≤ 1331 * Θ), mul_div_assoc', div_le_iff₀ (by positivity)]
  -- the powers of the scales
  have h4 : avg β L₀ / avg β 1 * ((L₀ : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N))
      ≤ K ^ 2 * (N₁ : ℝ) ^ 3 * avg β 1 * ((1 : ℝ) / L₀) ^ ε * (L₀ : ℝ) ^ 2 := by
    have h5 := avg_mul_le hβ hA le_rfl hL₀1
    have h6 := hA.avg_le hβ le_rfl hN
    have h7 : (N : ℝ) ^ 3 ≤ (N₁ : ℝ) ^ 3 := by gcongr
    rw [Nat.cast_one, mul_one] at h5
    rw [div_mul_eq_mul_div, div_le_iff₀ hA1]
    calc avg β L₀ * ((L₀ : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N))
        = (avg β L₀ * L₀) * ((L₀ : ℝ) ^ 2 * ((N : ℝ) ^ 3 * avg β N)) := by ring
      _ ≤ (K * avg β 1 * ((1 : ℝ) / L₀) ^ ε) * ((L₀ : ℝ) ^ 2 * ((N₁ : ℝ) ^ 3 * (K * avg β 1))) := by
          gcongr
      _ = _ := by ring
  calc √(avg β L₀ / avg β 1) * (C₄ * 648 * (√(1331 * Θ)
          * √((L₀ : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N))))
      = C₄ * 648 * √(1331 * Θ) * √(avg β L₀ / avg β 1
          * ((L₀ : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N))) := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ avg β L₀ / avg β 1)]; ring
    _ ≤ C₄ * 648 * √(1331 * Θ) * √(K ^ 2 * (N₁ : ℝ) ^ 3 * avg β 1 * ((1 : ℝ) / L₀) ^ ε
          * (L₀ : ℝ) ^ 2) := by gcongr
    _ = C₄ * 648 * √(1331 * Θ) * √(K ^ 2 * (N₁ : ℝ) ^ 3 * avg β 1 * ((1 : ℝ) / L₀) ^ ε) * L₀ := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ K ^ 2 * (N₁ : ℝ) ^ 3 * avg β 1 * ((1 : ℝ) / L₀) ^ ε),
          Real.sqrt_sq hL₀0.le]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Lemma 3.2.**  For a field `h > 0` that is weak on the scale `N` there is a radius `L` between
`N` and a fixed multiple of `N` such that the range of an increasing local function outside the cube
of radius `8 L` shrinks by a small factor times `√(A_L / A_a)` on sets in cubes of radius `a ≤ L`.
-/
theorem exists_contraction (hodds : ConditionalOdds β (avg β)) (hosc : OscillationBound β (avg β))
    {Θ : ℝ} (hΘ : 0 < Θ) {η : ℝ} (hη : 0 < η) : ∃ lam : ℕ, ∀ N : ℕ, 1 ≤ N →
      ∃ L : ℕ, N ≤ L ∧ L ≤ lam * N ∧ ∀ h : ℝ, WeakField β h N Θ →
        ∀ (x : Site) (a : ℕ) (B : Finset Site) (F : (Site → Bool) → ℝ), 1 ≤ a → a ≤ L →
          B ⊆ closedCube x a → IsLocal F → Monotone F →
          DependsOn F ((closedCube x (8 * L) : Finset Site) : Set Site)ᶜ →
          stateRange β (constField h) B F
            ≤ η * √(avg β L / avg β a) * stateRange β (constField h) (closedCube x (8 * L)) F := by
  have hK := hA.K_pos hβ
  have hK1 := hA.one_le
  have hε := hA.eps_pos
  obtain ⟨K₀, C, c, hK₀, hC, hc, hshell, hfar⟩ := exists_odds_bounds hA hβ hodds
  obtain ⟨H, hH, hoscH⟩ := exists_oscillation hβ hplus hA hosc
  set E := 2 * Real.exp c * Real.exp (C * K) * C with hE
  have hE0 : 0 < E := by positivity
  have hH1 : (1 : ℝ) < H := by exact_mod_cast (by omega : 1 < H)
  have hH0 : (0 : ℝ) < H := by linarith
  -- the exponents
  obtain ⟨m, hm⟩ := exists_nat_ge (2 / ε)
  rw [div_le_iff₀ hε] at hm
  set J := 3 * (m + 1) + 1 with hJ
  set δ : ℝ := ((H : ℝ) ^ J)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hδH : δ * (H : ℝ) ^ 2 ≤ 1 / 2 := by
    rw [hδ, inv_mul_le_iff₀ (by positivity)]
    have h1 : (H : ℝ) ^ 2 * 2 ≤ (H : ℝ) ^ 2 * H :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hH) (by positivity)
    have h2 : (H : ℝ) ^ 3 ≤ (H : ℝ) ^ J := pow_le_pow_right₀ hH1.le (by omega)
    nlinarith
  obtain ⟨M, κ, hM, hκ, hoscδ⟩ := hoscH δ hδ0
  -- the distance of the last scale from the magnetic scale
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, K * Θ / κ ≤ (H : ℝ) ^ s₀ :=
    (pow_unbounded_of_one_lt (K * Θ / κ) hH1).imp fun _ h => h.le
  rw [div_le_iff₀ hκ] at hs₀
  -- the number of scales
  set G₁ : ℝ := E * (K * 32 ^ 3 * (H : ℝ) ^ (J * s₀)) with hG₁
  set G₂ : ℝ := E * (M * (48 * K) * √(1331 * Θ) * (2 * K ^ 2)) with hG₂
  have hlim : Tendsto (fun s : ℕ => G₁ * ((H : ℝ)⁻¹) ^ s + G₂ * (((H : ℝ)⁻¹) ^ ε) ^ s) atTop
      (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hH0.le)
      (inv_lt_one_of_one_lt₀ hH1)).const_mul G₁
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.rpow_nonneg (inv_nonneg.mpr hH0.le) ε)
      (Real.rpow_lt_one (inv_nonneg.mpr hH0.le) (inv_lt_one_of_one_lt₀ hH1) hε)).const_mul G₂
    simpa using h1.add h2
  obtain ⟨s, hsη, hss₀, hsK⟩ := ((hlim.eventually_le_const hη).and
    ((eventually_ge_atTop s₀).and
      ((tendsto_pow_atTop_atTop_of_one_lt hH1).eventually_gt_atTop K₀))).exists
  -- one `L` for the small `N`
  set N₁ := H ^ s with hN₁
  obtain ⟨C₄, hC₄, hsingle⟩ := exists_singleton_range_le hβ hplus (Real.sqrt_nonneg Θ)
  set G₃ : ℝ := E * (C₄ * 648 * √(1331 * Θ)) with hG₃
  have hlim₂ : Tendsto (fun L : ℕ => G₃ * √(K ^ 2 * (N₁ : ℝ) ^ 3 * avg β 1 * ((1 : ℝ) / L) ^ ε))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ => ((1 : ℝ) / L) ^ ε) atTop (𝓝 0) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const (p := ε) (Or.inr hε.le)
      rwa [Real.zero_rpow hε.ne'] at this
    have h2 := ((h1.const_mul (K ^ 2 * (N₁ : ℝ) ^ 3 * avg β 1)).sqrt).const_mul G₃
    simpa using h2
  obtain ⟨L₀, hL₀η, hL₀N, hL₀K⟩ := ((hlim₂.eventually_le_const hη).and
    ((eventually_ge_atTop N₁).and (tendsto_natCast_atTop_atTop.eventually_gt_atTop K₀))).exists
  refine ⟨max (H ^ (s * m)) L₀, fun N hN => ?_⟩
  rcases lt_or_ge N N₁ with hsmallN | hlargeN
  · have hN₁1 : 1 ≤ N₁ := hN.trans hsmallN.le
    exact ⟨L₀, hsmallN.le.trans hL₀N, (le_max_right _ _).trans (Nat.le_mul_of_pos_right _ hN),
      fun h hw x a B F ha haL hB hF hmono hdep => contraction_small hβ hplus hA hC hshell hfar hC₄ hΘ
        hsingle hE hE0 hN hsmallN.le (hN₁1.trans hL₀N) hL₀K hL₀η hw x ha haL hB hF hmono hdep⟩
  · set Q : ℝ := (H : ℝ) ^ s with hQ
    have hQ1 : 1 ≤ Q := one_le_pow₀ hH1.le
    have hQ0 : 0 < Q := by linarith
    have hN₁0 : 0 < N₁ := by positivity
    have hQN : (N₁ : ℝ) = Q := by rw [hN₁, hQ]; push_cast; rfl
    set L := H ^ (s * m) * N with hL
    set d := N / N₁ with hd
    have hd1 : 1 ≤ d := (Nat.one_le_div_iff hN₁0).mpr hlargeN
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hdN : (d : ℝ) * Q ≤ N := by
      rw [← hQN]; exact_mod_cast Nat.div_mul_le_self N N₁
    have hNd : (N : ℝ) ≤ 2 * Q * d := by
      have h1 : N < N₁ * (d + 1) := Nat.lt_mul_div_succ N hN₁0
      have h2 : (N : ℝ) < Q * (d + 1) := by rw [← hQN]; exact_mod_cast h1
      have h3 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      nlinarith
    have hLreal : (L : ℝ) = Q ^ m * N := by rw [hL, hQ, ← pow_mul]; push_cast; rfl
    have hNL : N ≤ L := Nat.le_mul_of_pos_left N (by positivity)
    have hL1 : 1 ≤ L := hN.trans hNL
    have hNL' : (N : ℝ) ≤ L := by exact_mod_cast hNL
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
    refine ⟨L, hNL, Nat.mul_le_mul_right N (le_max_left _ _),
      fun h hw x a B F ha haL hB hF hmono hdep => ?_⟩
    have hAd := avg_pos hβ hd1
    have hAN := avg_pos hβ hN
    have hAL := avg_pos hβ hL1
    set j := s - s₀ with hj
    -- the scales up to `j` stay below `N / H ^ s₀`
    have hscale : ∀ i ≤ j, H ^ s₀ * (H ^ i * d) ≤ N := fun i hi => by
      calc H ^ s₀ * (H ^ i * d) = H ^ (s₀ + i) * d := by rw [pow_add]; ring
        _ ≤ N₁ * d := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ N := Nat.mul_div_le N N₁
    have hjL : H ^ j * d ≤ L :=
      (Nat.le_mul_of_pos_left _ (by positivity)).trans ((hscale j le_rfl).trans hNL)
    have hdL : d ≤ L := (Nat.div_le_self N N₁).trans hNL
    have hsmall : ∀ i < j, h ^ 2 * (((H ^ (i + 1) * d : ℕ) : ℝ) ^ 6 * avg β (H ^ (i + 1) * d)) ≤ κ := by
      intro i hi
      exact field_scale_le hβ hA hH1 hκ hs₀ hN
        (hd1.trans (Nat.le_mul_of_pos_left d (by positivity)))
        (by exact_mod_cast hscale (i + 1) (by omega)) hw
    have hX := sum_patch_ranges_le hβ hplus hA hH hδ0.le hM hδH hoscδ hd1 hjL hw hsmall x hF hmono
      hdep
    have hK₀d : K₀ * d < L := by
      calc K₀ * d < Q * d := mul_lt_mul_of_pos_right hsK hd0
        _ = d * Q := mul_comm _ _
        _ ≤ N := hdN
        _ ≤ L := hNL'
    refine (stateRange_le_average hβ hplus hA hC hshell hfar h ha haL hd1 hK₀d hdL hB hF hmono hdep
      hX).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans ?_ hsη)
      (Real.sqrt_nonneg _)) (stateRange_nonneg hβ hplus _ _ hF.continuous hmono)
    rw [← hE, hG₁, hG₂, mul_assoc E, mul_assoc E, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hE0.le
    rw [add_div, mul_add]
    have hρ : (Q⁻¹) ^ ε = (((H : ℝ)⁻¹) ^ ε) ^ s := by
      rw [hQ, ← inv_pow, ← Real.rpow_natCast ((H : ℝ)⁻¹) s, ← Real.rpow_mul (by positivity),
        mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
    rw [← hρ]
    exact add_le_add (last_scale_le hβ hA hH0 hQ hJ hδ (by omega) hd1 hdL hNd hLreal)
      (covariance_scales_le hβ hA hQ1 hM hΘ hm hd1 hN hL1 hdN hNd hLreal)

end State

end IsingMag

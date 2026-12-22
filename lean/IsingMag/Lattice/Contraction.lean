-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.ShellBound
public import IsingMag.Lattice.ShellCovariance
public import IsingMag.Lattice.SingleSite

/-!
# Lemma 3.2: contraction across a shell

In a field of the magnetic size the range of an increasing function on a set of radius `a ≤ L`, for
a suitable `L` of the order of the magnetic scale `N`, is at most a small multiple of
`√(A_L / A_a)` times its range on the cube of radius `8 L`.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β ε K : ℝ}

/-- The field `h` has the size of the magnetic scale `N`: `h² N⁶ A_N` and the ratio of `m(h) / h` to
the susceptibility `N³ A_N` are at most `Θ`. -/
structure WeakField (β h : ℝ) (N : ℕ) (Θ : ℝ) : Prop where
  pos : 0 < h
  small : h ^ 2 * ((N : ℝ) ^ 6 * avg β N) ≤ Θ
  response : magnetization β h ≤ Θ * h * ((N : ℝ) ^ 3 * avg β N)

theorem WeakField.div_le {h Θ : ℝ} {N : ℕ} (hw : WeakField β h N Θ) :
    magnetization β h / h ≤ Θ * ((N : ℝ) ^ 3 * avg β N) := by
  rw [div_le_iff₀ hw.pos]
  linarith [hw.response]

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (hA : AvgBounds β ε K)

include hβ hplus hA

/-- (3.5) at the magnetic scale. -/
theorem covar_sum_cube_le {h Θ : ℝ} {N L : ℕ} (hL : 1 ≤ L) (hw : WeakField β h N Θ) (x : Site)
    {F : (Site → Bool) → ℝ} (hF : IsLocal F) (hmono : Monotone F) :
    ∑ y ∈ closedCube x (5 * L), covar β (constField h) F (fun σ => spin (σ y))
      ≤ stateRange β (constField h) (closedCube x (8 * L)) F
        * √(1331 * Θ * ((L : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N))) := by
  refine (covar_sum_spins_le hβ hplus hA hw.pos _ hF hmono).trans ?_
  refine mul_le_mul (stateRange_mono hβ hplus _ (closedCube_mono x (by omega)) hF.continuous hmono)
    (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (stateRange_nonneg hβ hplus _ _ hF.continuous hmono)
  rw [card_closedCube]
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hm0 : 0 ≤ magnetization β h / h := by
    refine le_trans ?_ (sum_covar_le hβ hplus hw.pos 0 ∅)
    simp
  have h1 : (((2 * (5 * L) + 1) ^ 3 : ℕ) : ℝ) ≤ 1331 * (L : ℝ) ^ 3 := by
    push_cast
    calc (2 * (5 * (L : ℝ)) + 1) ^ 3 ≤ (11 * (L : ℝ)) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ 1331 * (L : ℝ) ^ 3 * (Θ * ((N : ℝ) ^ 3 * avg β N)) :=
        mul_le_mul h1 hw.div_le hm0 (by positivity)
    _ = _ := by ring

/-- The averages at the scales `H ^ i d`. -/
theorem sqrt_avg_scale_le {H d : ℕ} (hH : 2 ≤ H) (hd : 1 ≤ d) (i : ℕ) :
    √(avg β d) ≤ K * (H : ℝ) ^ i * √(avg β (H ^ i * d)) := by
  have hK := hA.K_pos hβ
  have hK1 := hA.one_le
  have hH0 : (0 : ℝ) < H := by positivity
  have hle : d ≤ H ^ i * d := Nat.le_mul_of_pos_left d (by positivity)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hAi := avg_pos hβ (hd.trans hle)
  have hg := hA.growth d (H ^ i * d) hd hle
  have hq : ((H ^ i * d : ℕ) : ℝ) / d = (H : ℝ) ^ i := by push_cast; field_simp
  have hq1 : (1 : ℝ) ≤ (H : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ H))
  rw [hq] at hg
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hAi.le]
  refine hg.trans (mul_le_mul_of_nonneg_right ?_ hAi.le)
  calc K * ((H : ℝ) ^ i) ^ (3 / 2 : ℝ) ≤ K * ((H : ℝ) ^ i) ^ (2 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ hK.le
        exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
    _ = K * ((H : ℝ) ^ i) ^ 2 := by norm_cast
    _ ≤ K ^ 2 * ((H : ℝ) ^ i) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith
    _ = _ := by ring

/-- The sum of the weights of the scales. -/
theorem sum_scale_weights_le {H d : ℕ} (hH : 2 ≤ H) (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδH : δ * (H : ℝ) ^ 2 ≤ 1 / 2) (j : ℕ) :
    ∑ i ∈ range j, δ ^ i * (24 * ((H ^ i * d : ℕ) : ℝ) / (d ^ 3 * √(avg β (H ^ i * d))))
      ≤ 48 * K / ((d : ℝ) ^ 2 * √(avg β d)) := by
  have hK := hA.K_pos hβ
  have hH0 : (0 : ℝ) < H := by positivity
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hAd := avg_pos hβ hd
  have hs := Real.sqrt_pos.mpr hAd
  have hterm : ∀ i ∈ range j, δ ^ i * (24 * ((H ^ i * d : ℕ) : ℝ) / (d ^ 3 * √(avg β (H ^ i * d))))
      ≤ 24 * K / ((d : ℝ) ^ 2 * √(avg β d)) * (1 / 2) ^ i := by
    intro i _
    have hAi := avg_pos hβ (hd.trans (Nat.le_mul_of_pos_left d (by positivity : 0 < H ^ i)))
    have hsi := Real.sqrt_pos.mpr hAi
    have h1 := sqrt_avg_scale_le hβ hplus hA hH hd i
    have h2 : 24 * ((H ^ i * d : ℕ) : ℝ) / (d ^ 3 * √(avg β (H ^ i * d)))
        ≤ 24 * K / ((d : ℝ) ^ 2 * √(avg β d)) * ((H : ℝ) ^ 2) ^ i := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      have h3 : (24 * ((H : ℝ) ^ i * d)) * (d ^ 2 * √(avg β d))
          ≤ (24 * ((H : ℝ) ^ i * d)) * (d ^ 2 * (K * (H : ℝ) ^ i * √(avg β (H ^ i * d)))) := by
        gcongr
      refine h3.trans (le_of_eq ?_)
      rw [← pow_mul, mul_comm 2 i, pow_mul]
      ring
    calc _ ≤ δ ^ i * (24 * K / ((d : ℝ) ^ 2 * √(avg β d)) * ((H : ℝ) ^ 2) ^ i) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hδ i)
      _ = 24 * K / ((d : ℝ) ^ 2 * √(avg β d)) * (δ * (H : ℝ) ^ 2) ^ i := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hgeo : ∑ i ∈ range j, (1 / 2 : ℝ) ^ i ≤ 2 := by
    have := Summable.sum_le_tsum (range j) (fun i _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num), (by norm_num : (1 - 1 / 2 : ℝ)⁻¹ = 2)]
      at this
  calc _ ≤ 24 * K / ((d : ℝ) ^ 2 * √(avg β d)) * 2 := by gcongr
    _ = _ := by ring

/-- The number of patches of one shell between `3 L` and `4 L`. -/
theorem card_shellKeys_le' {x : Site} {L d v : ℕ} (hd : 1 ≤ d) (hdL : d ≤ L) (h3 : 3 * L ≤ v)
    (h4 : v ≤ 4 * L) : ((shellKeys x d v).card : ℝ) ≤ (16 * L / d) ^ 3 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine (card_shellKeys_le hd (by omega)).trans ?_
  have : (v : ℝ) ≤ 4 * L := by exact_mod_cast h4
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (by linarith) hd0.le) 3

/-- The sum over all shells and patches of the ranges on the cubes about the patches. -/
theorem sum_patch_ranges_le {H : ℕ} (hH : 2 ≤ H) {δ M κ h Θ : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hδH : δ * (H : ℝ) ^ 2 ≤ 1 / 2)
    (hosc : ∀ (z : Site) (d : ℕ), 1 ≤ d → ∀ h : ℝ, 0 ≤ h →
      h ^ 2 * (((H * d : ℕ) : ℝ) ^ 6 * avg β (H * d)) ≤ κ →
      ∀ F : (Site → Bool) → ℝ, IsLocal F → Monotone F →
        DependsOn F ((closedCube z (H * d) : Finset Site) : Set Site)ᶜ →
        stateRange β (constField h) (closedCube z d) F
          ≤ δ * stateRange β (constField h) (closedCube z (H * d)) F
            + M * covar β (constField h) F (blockSpin (closedCube z d) (avg β d)))
    {N L d j : ℕ} (hd : 1 ≤ d) (hjL : H ^ j * d ≤ L) (hw : WeakField β h N Θ)
    (hsmall : ∀ i < j, h ^ 2 * (((H ^ (i + 1) * d : ℕ) : ℝ) ^ 6 * avg β (H ^ (i + 1) * d)) ≤ κ)
    (x : Site) {F : (Site → Bool) → ℝ} (hF : IsLocal F) (hmono : Monotone F)
    (hdep : DependsOn F ((closedCube x (8 * L) : Finset Site) : Set Site)ᶜ) :
    ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v,
        stateRange β (constField h) (patch x d v k) F
      ≤ ((L + 1) * (16 * L / d) ^ 3 * δ ^ j
          + M * (48 * K / ((d : ℝ) ^ 2 * √(avg β d)))
            * √(1331 * Θ * ((L : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N))))
        * stateRange β (constField h) (closedCube x (8 * L)) F := by
  have hHj : ∀ i ≤ j, H ^ i * d ≤ L := fun i hi =>
    (Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by omega) hi)).trans hjL
  have hdL : d ≤ L := by simpa using hHj 0 (by omega)
  have hL : 1 ≤ L := hd.trans hdL
  set D := stateRange β (constField h) (closedCube x (8 * L)) F with hD
  have hD0 : 0 ≤ D := stateRange_nonneg hβ hplus _ _ hF.continuous hmono
  set S := ∑ y ∈ closedCube x (5 * L), covar β (constField h) F fun σ => spin (σ y) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun y _ =>
    covar_spin_nonneg hβ hplus hA _ hF.continuous hmono y
  have hSD := covar_sum_cube_le hβ hplus hA hL hw x hF hmono
  rw [← hS, ← hD] at hSD
  let c : ℕ → ℕ → Site → ℝ := fun i v k => covar β (constField h) F
    (blockSpin (closedCube (patchCentre x d v k) (H ^ i * d)) (avg β (H ^ i * d)))
  have hpatch : ∀ v ∈ Icc (3 * L) (4 * L), ∀ k ∈ shellKeys x d v,
      stateRange β (constField h) (patch x d v k) F
        ≤ δ ^ j * D + ∑ i ∈ range j, δ ^ i * (M * c i v k) := by
    intro v hv k hk
    have hv4 : (v : ℝ) ≤ 4 * L := by exact_mod_cast (mem_Icc.mp hv).2
    have hsub : closedCube (patchCentre x d v k) (H ^ j * d) ⊆ closedCube x (8 * L) := by
      refine closedCube_subset ?_
      rw [dist_patchCentre hk]
      have : ((H ^ j * d : ℕ) : ℝ) ≤ L := by exact_mod_cast hjL
      push_cast at this ⊢
      linarith
    have h1 := stateRange_iterate hβ hplus hA hH hδ hw.pos.le hosc (patchCentre x d v k) hd hF
      hmono j hsmall (dependsOn_mono_set (Set.compl_subset_compl.mpr (coe_subset.mpr hsub)) hdep)
    refine (stateRange_mono hβ hplus _ (patch_subset_closedCube hd hk) hF.continuous hmono).trans
      (h1.trans ?_)
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (stateRange_mono hβ hplus _ hsub hF.continuous hmono) (pow_nonneg hδ j)) _
  refine (Finset.sum_le_sum fun v hv => Finset.sum_le_sum (hpatch v hv)).trans ?_
  simp only [Finset.sum_add_distrib]
  have hfirst : ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v, δ ^ j * D
      ≤ (L + 1) * (16 * L / d) ^ 3 * δ ^ j * D := by
    have h1 : ∀ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v, δ ^ j * D
        ≤ (16 * L / d) ^ 3 * (δ ^ j * D) := fun v hv => by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_shellKeys_le' hβ hplus hA hd hdL (mem_Icc.mp hv).1
        (mem_Icc.mp hv).2) (mul_nonneg (pow_nonneg hδ j) hD0)
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, (by omega : 4 * L + 1 - 3 * L = L + 1)]
    push_cast
    ring
  have hsecond : ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v,
        ∑ i ∈ range j, δ ^ i * (M * c i v k)
      ≤ M * (48 * K / ((d : ℝ) ^ 2 * √(avg β d))) * S := by
    have hswap : ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v,
          ∑ i ∈ range j, δ ^ i * (M * c i v k)
        = ∑ i ∈ range j, δ ^ i * (M * ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v, c i v k) := by
      rw [Finset.sum_congr rfl fun v _ => Finset.sum_comm, Finset.sum_comm]
      simp only [Finset.mul_sum]
    rw [hswap]
    have h1 : ∀ i ∈ range j, δ ^ i * (M * ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v, c i v k)
        ≤ M * S * (δ ^ i * (24 * ((H ^ i * d : ℕ) : ℝ) / (d ^ 3 * √(avg β (H ^ i * d))))) := by
      intro i hi
      have h2 := sum_covar_patches_le hβ hplus hA (constField h) x hd
        (Nat.le_mul_of_pos_left d (by positivity : 0 < H ^ i)) (hHj i (mem_range.mp hi).le)
        hF.continuous hmono
      calc _ ≤ δ ^ i * (M * (24 * ((H ^ i * d : ℕ) : ℝ) / (d ^ 3 * √(avg β (H ^ i * d))) * S)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hM) (pow_nonneg hδ i)
        _ = _ := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    calc _ ≤ M * S * (48 * K / ((d : ℝ) ^ 2 * √(avg β d))) :=
          mul_le_mul_of_nonneg_left (sum_scale_weights_le hβ hplus hA hH hd hδ hδH j)
            (mul_nonneg hM hS0)
      _ = _ := by ring
  refine (add_le_add hfirst hsecond).trans ?_
  refine le_trans ?_ (le_of_eq (add_mul _ _ _).symm)
  refine add_le_add le_rfl ?_
  have hK := hA.K_pos hβ
  rw [mul_assoc (M * _)]
  refine mul_le_mul_of_nonneg_left (hSD.trans (le_of_eq (mul_comm _ _))) (by positivity)

end State

end IsingMag

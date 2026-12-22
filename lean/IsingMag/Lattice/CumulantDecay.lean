-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.ClusterDecay
public import IsingMag.Lattice.CumulantSplit
public import IsingMag.Lattice.TupleGap

/-!
# Exponential decay of the scaled cumulants

`cumulant_decay`: for all `R ≥ R₀` the scaled cumulant of the spins at `n` sites is at most a constant
times the pairing weight of the sites times `exp (-c M / R)`, where `M` is the distance of any two of the
sites.  The constants depend on `t` and `n`.

If `M` is large compared with `n R`, there is a gap of length `D ≥ R` in one coordinate, with `D` at
least about `M / n`.  The moments factorize along this gap up to `C exp (-c D / R)`, and a cumulant
vanishes if the moments factorize.  If `M` is at most a multiple of `n R`, the bound follows from the
moment bound.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {Δ : ℝ}

/-- The scaled cumulant is the cumulant of the scaled moments. -/
theorem scaledCumulant_eq (R t : ℝ) {n : ℕ} (z : Fin n → Site) :
    scaledCumulant R t z = cumulantOf (scaledMoment R t z) Finset.univ := by
  rw [scaledCumulant, jointCumulant_eq_cumulantOf, cumulantOf, cumulantOf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have h1 : ∏ B ∈ π.parts, scaledMoment R t z B
      = bScale criticalScale R ^ n * ∏ B ∈ π.parts, ∫ σ, ∏ i ∈ B, spin (σ (z i))
          ∂(criticalState (t / criticalScale R) : Measure (Site → Bool)) := by
    simp only [scaledMoment]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, π.sum_card_parts, Finset.card_univ,
      Fintype.card_fin]
  rw [h1]
  ring

/-- **Exponential decay of the scaled cumulants.** -/
theorem cumulant_decay (hin : CriticalInputs Δ) : CumulantDecay := by
  intro t ht n
  have hβ := criticalCoupling_nonneg
  obtain ⟨C₁, hC₁, hmom⟩ := exists_moment_bound hin ht
  obtain ⟨c, C₂, R₀, hc, hC₂, hR₀, hcluster⟩ := cluster_decay hin ht n
  set c₀ := cumulantConst (Finset.univ : Finset (Fin n)) with hc₀
  have hc₀0 : 0 ≤ c₀ := cumulantConst_nonneg _
  set K : ℝ := ((Fintype.card (Fin n)).factorial : ℝ) ^ 2 with hK
  have hK1 : 1 ≤ K := one_le_pow₀ (by exact_mod_cast Nat.factorial_pos _)
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hC₁0 : 0 ≤ C₁ := zero_le_one.trans hC₁
  -- the constant of the bounds for the blocks
  set K₁ : ℝ := C₁ ^ n * C₁ ^ n * K + C₂ * K with hK₁
  have hpow1 : 1 ≤ C₁ ^ n := one_le_pow₀ hC₁
  have hK₁1 : 1 ≤ K₁ := by
    have h1 : 1 ≤ C₁ ^ n * C₁ ^ n * K :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hpow1 hpow1) hK1
    have h2 : 0 ≤ C₂ * K := mul_nonneg hC₂.le hK0
    linarith
  have hK₁0 : 0 ≤ K₁ := zero_le_one.trans hK₁1
  set c' := c / (n + 1) with hc'
  have hc'0 : 0 < c' := by positivity
  refine ⟨c', (c₀ + 1) * (K₁ ^ n * K ^ n) * Real.exp (2 * c), R₀, hc'0, by positivity, hR₀,
    fun R hR z i j => ?_⟩
  have hR1 : 1 ≤ R := hR₀.trans hR
  have hR0 : 0 < R := by linarith
  have hs : 0 < criticalScale R := blockScale_pos hβ hR1
  have hb0 : 0 < bScale criticalScale R := div_pos (by positivity) hs
  set W := pairingWeight R z with hW
  have hW0 : ∀ B, 0 ≤ W B := pairingWeight_nonneg hR0.le z
  have hP : ∀ a b, 0 ≤ pairWeight R (z a - z b) := fun a b =>
    zero_le_one.trans (one_le_pairWeight hR0.le _)
  -- bounds for the moments
  have hS : ∀ B, |scaledMoment R t z B| ≤ C₁ ^ n * W B := fun B => by
    obtain ⟨h1, h2⟩ := hmom R t hR1 ht.le le_rfl (Fin n) z B
    have h3 : 0 ≤ scaledMoment R t z B := mul_nonneg (pow_nonneg hb0.le _) h1
    rw [abs_of_nonneg h3]
    refine h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC₁ ?_) (hW0 B))
    exact (card_le_univ B).trans (by simp)
  have hK₁C : C₁ ^ n ≤ K₁ := by
    have h1 : C₁ ^ n * 1 ≤ C₁ ^ n * (C₁ ^ n * K) := mul_le_mul_of_nonneg_left
      (one_le_mul_of_one_le_of_one_le hpow1 hK1) (by positivity)
    have h2 : 0 ≤ C₂ * K := mul_nonneg hC₂.le hK0
    calc C₁ ^ n = C₁ ^ n * 1 := (mul_one _).symm
      _ ≤ C₁ ^ n * (C₁ ^ n * K) := h1
      _ ≤ K₁ := by rw [hK₁]; linarith
  have hm : ∀ B : Finset (Fin n), B ⊆ Finset.univ → |scaledMoment R t z B| ≤ K₁ * W B :=
    fun B _ => (hS B).trans (mul_le_mul_of_nonneg_right hK₁C (hW0 B))
  -- products over the blocks of a partition
  have hprod : ∀ π : Finpartition (Finset.univ : Finset (Fin n)),
      ∏ B ∈ π.parts, K₁ * W B ≤ K₁ ^ n * K ^ n * W Finset.univ := fun π => by
    have hcard : π.parts.card ≤ n := π.card_parts_le_card.trans (by simp)
    have h1 := prod_pairingSum_le hP π
    have hn : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [hn] at h1
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    refine mul_le_mul (pow_le_pow_right₀ hK₁1 hcard) ?_ (Finset.prod_nonneg fun B _ => hW0 B)
      (by positivity)
    exact h1
  have hP0 : 0 ≤ K₁ ^ n * K ^ n * W Finset.univ := mul_nonneg (by positivity) (hW0 _)
  rw [scaledCumulant_eq]
  obtain ⟨k, s, D, p, q, hD, hgap, hp, hq⟩ := exists_gap z i j
  have hM : ‖z i - z j‖ ≤ (n + 1) * ((D : ℝ) + 1) :=
    hD.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hexpo : c' * ‖z i - z j‖ / R ≤ c * (D + 1) / R := by
    refine div_le_div_of_nonneg_right ?_ hR0.le
    calc c' * ‖z i - z j‖ ≤ c' * ((n + 1) * ((D : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hM hc'0.le
      _ = c * (D + 1) := by rw [hc']; field_simp
  have hfinal : ∀ ε : ℝ, 0 ≤ ε →
      ε ≤ Real.exp (2 * c) * Real.exp (-(c' * ‖z i - z j‖ / R)) →
      c₀ * (ε * (K₁ ^ n * K ^ n * W Finset.univ)) ≤ (c₀ + 1) * (K₁ ^ n * K ^ n) * Real.exp (2 * c)
        * Real.exp (-(c' * ‖z i - z j‖ / R)) * W Finset.univ := fun ε hε0 hε => by
    calc c₀ * (ε * (K₁ ^ n * K ^ n * W Finset.univ))
        ≤ (c₀ + 1) * ((Real.exp (2 * c) * Real.exp (-(c' * ‖z i - z j‖ / R)))
            * (K₁ ^ n * K ^ n * W Finset.univ)) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hε hP0) (mul_nonneg hε0 hP0)
            (by linarith)
      _ = _ := by ring
  rcases lt_or_ge (D : ℝ) R with hDR | hDR
  · -- all sites are close to each other
    have h1 := abs_cumulantOf_le hm hP0 hprod
    rw [← one_mul (K₁ ^ n * K ^ n * W Finset.univ)] at h1
    refine h1.trans (hfinal 1 zero_le_one ?_)
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have h2 : c * ((D : ℝ) + 1) / R ≤ 2 * c := by
      rw [div_le_iff₀ hR0]
      nlinarith
    linarith
  · -- the two sides of the gap
    have hD0 : 0 < D := by
      have : (0 : ℝ) < D := by linarith
      exact_mod_cast this
    set I : Finset (Fin n) := Finset.univ.filter fun l => z l k ≤ s with hI
    set J : Finset (Fin n) := Finset.univ.filter fun l => ¬ z l k ≤ s with hJ
    have hIJ : Disjoint I J := Finset.disjoint_filter_filter_not _ _ _
    have hunion : I ∪ J = Finset.univ := Finset.filter_union_filter_not_eq _ _
    have hIne : I.Nonempty := ⟨p, by simp [hI, hp]⟩
    have hJne : J.Nonempty := ⟨q, by simp only [hJ, mem_filter, mem_univ, true_and]; omega⟩
    set ε := Real.exp (-(c * D / R)) with hε
    have hε0 : 0 < ε := Real.exp_pos _
    have hsplit : ∀ B : Finset (Fin n), B ∩ I ∪ B ∩ J = B := fun B => by
      rw [← inter_union_distrib_left, hunion, inter_univ]
    have hBd : ∀ B : Finset (Fin n), Disjoint (B ∩ I) (B ∩ J) := fun B =>
      hIJ.mono inter_subset_right inter_subset_right
    have hWW : ∀ B, W (B ∩ I) * W (B ∩ J) ≤ K * W B := fun B => by
      have h1 := mul_pairingSum_le hP (hBd B)
      rw [hsplit B] at h1
      exact h1
    have hm' : ∀ B : Finset (Fin n), B ⊆ Finset.univ →
        |scaledMoment R t z (B ∩ I) * scaledMoment R t z (B ∩ J)| ≤ K₁ * W B := fun B _ => by
      rw [abs_mul]
      calc |scaledMoment R t z (B ∩ I)| * |scaledMoment R t z (B ∩ J)|
          ≤ (C₁ ^ n * W (B ∩ I)) * (C₁ ^ n * W (B ∩ J)) :=
            mul_le_mul (hS _) (hS _) (abs_nonneg _) (mul_nonneg (by positivity) (hW0 _))
        _ = C₁ ^ n * C₁ ^ n * (W (B ∩ I) * W (B ∩ J)) := by ring
        _ ≤ C₁ ^ n * C₁ ^ n * (K * W B) := mul_le_mul_of_nonneg_left (hWW B) (by positivity)
        _ = C₁ ^ n * C₁ ^ n * K * W B := by ring
        _ ≤ K₁ * W B := by
            refine mul_le_mul_of_nonneg_right ?_ (hW0 B)
            rw [hK₁]
            linarith [mul_nonneg hC₂.le hK0]
    have hdiff : ∀ B : Finset (Fin n), B ⊆ Finset.univ →
        |scaledMoment R t z B - scaledMoment R t z (B ∩ I) * scaledMoment R t z (B ∩ J)|
          ≤ ε * (K₁ * W B) := fun B _ => by
      have h1 := hcluster R hR z k s D (B ∩ I) (B ∩ J) hDR
        (fun a ha => (mem_filter.mp (mem_inter.mp ha).2).2)
        fun b hb => (hgap b).resolve_left (mem_filter.mp (mem_inter.mp hb).2).2
      rw [hsplit B] at h1
      refine h1.trans ?_
      calc C₂ * ε * (W (B ∩ I) * W (B ∩ J)) ≤ C₂ * ε * (K * W B) :=
            mul_le_mul_of_nonneg_left (hWW B) (by positivity)
        _ = ε * (C₂ * K * W B) := by ring
        _ ≤ ε * (K₁ * W B) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hW0 B)) hε0.le
            have h2 : 0 ≤ C₁ ^ n * C₁ ^ n * K := by positivity
            rw [hK₁]
            linarith
    have hempty : scaledMoment R t z ∅ = 1 := by simp [scaledMoment]
    have h1 := abs_cumulantOf_le_of_split hIJ hIne hJne hunion hempty hε0.le hm hm' hdiff hP0 hprod
    refine h1.trans (hfinal ε hε0.le ?_)
    rw [hε, ← Real.exp_add, Real.exp_le_exp]
    have h2 : c * ((D : ℝ) + 1) / R = c * D / R + c / R := by ring
    have h3 : c / R ≤ c := div_le_self hc.le hR1
    linarith

end IsingMag

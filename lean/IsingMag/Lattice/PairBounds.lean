-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Flip
public import IsingMag.Lattice.PairLower
public import IsingMag.Lattice.Steps
import IsingMag.Proofs.Magnetic
import IsingMag.Proofs.Sequences

/-!
# The two-sided bounds (1.3), the lattice mass and its exponent

* `pair_bounds`: (1.3), from the decay of the pair covariance beyond the magnetic scale.
* `axis_mass`: the inverse correlation length along an axis exists and has order `1 / R` at the field
  `t / s_R` (4.1).
* `mass_exponent`: the correlation length diverges like `|h|^(-1 / y_h)`, on the logarithmic scale.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingMag

variable {Δ : ℝ}

/-- **The two-sided bounds (1.3).** -/
theorem pair_bounds (hin : CriticalInputs Δ) (hdecay : PairDecay) : PairBounds := by
  intro t₀ t₁ ht₀ ht
  have ht₁ : 0 < t₁ := ht₀.trans_le ht
  have hβ := criticalCoupling_nonneg
  have hmom := hin.limit.toZeroFieldMoments
  have hplus := tendsto_plusMean hβ hmom hin.plus
  obtain ⟨ε, K, hA⟩ := exists_avgBounds hβ hin.pair hin.ratio
  have hK := hA.K_pos hβ
  obtain ⟨c₁, C₁, R₀, hc₁, hC₁, hR₀, hlow⟩ := exists_pair_lower hβ hA hmom hin.plus ht₁
  obtain ⟨c₂, C₂, hc₂, hC₂, hup⟩ := hdecay t₀ t₁ ht₀ ht
  set C₃ : ℝ := max (16 * K * C₂) (8 * K ^ 2 * Real.exp (c₂ * (C₂ + 1))) with hC₃
  have hC₃0 : 0 < C₃ := lt_max_of_lt_left (by positivity)
  refine ⟨min c₁ c₂, max C₁ C₃, R₀, by positivity, by positivity,
    fun t R h0 h1 hR x => ?_⟩
  have hR1 : 1 ≤ R := hR₀.trans hR
  have hR0 : 0 < R := by linarith
  have hs : 0 < criticalScale R := blockScale_pos hβ hR1
  change min c₁ c₂ * ravg criticalCoupling (min (siteLength x) R)
        * Real.exp (-(max C₁ C₃ * siteLength x / R)) ≤ stateCov (t / criticalScale R) x ∧
      stateCov (t / criticalScale R) x
        ≤ max C₁ C₃ * ravg criticalCoupling (min (siteLength x) R)
          * Real.exp (-(min c₁ c₂ * siteLength x / R))
  set n := siteLength x with hn
  have hn1 : 1 ≤ n := one_le_siteLength x
  have hmin1 : 1 ≤ min n R := le_min hn1 hR1
  have hB := ravg_pos hβ hmin1
  set B := ravg criticalCoupling (min n R) with hBdef
  have hexp : ∀ {a b : ℝ}, a ≤ b → Real.exp (-(b * n / R)) ≤ Real.exp (-(a * n / R)) :=
    fun hab => Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hab (by linarith)) hR0.le))
  constructor
  · -- the lower bound, at the field `|t| / s_R`
    have habs : |t / criticalScale R| = |t| / criticalScale R := by rw [abs_div, abs_of_pos hs]
    rw [← stateCov_abs hplus, habs]
    refine le_trans ?_ (hlow R |t| hR (abs_nonneg t) h1 x)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (min_le_left _ _) hB.le) (hexp (le_max_left _ _))
      (Real.exp_pos _).le (by positivity)
  · -- the upper bound
    have hgoal : stateCov (t / criticalScale R) x ≤ C₃ * B * Real.exp (-(c₂ * n / R)) := by
      rcases le_or_gt (C₂ * R) ‖x‖ with hfar | hnear
      · have hx : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hfar)
        obtain ⟨k, -, hk1, hk2⟩ := exists_siteLength_eq hx
        have hxn : ‖x‖ = n := by rw [hk1, hn, hk2]
        have h2 := (le_abs_self _).trans (hup t R h0 h1 hR1 x hfar)
        rw [hxn] at h2
        refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        have h3 := hA.ravg_le hβ hmin1 (min_le_right n R)
        calc C₂ * realAverage criticalCorr R ≤ C₂ * (16 * K * B) :=
              mul_le_mul_of_nonneg_left h3 hC₂.le
          _ = 16 * K * C₂ * B := by ring
          _ ≤ C₃ * B := mul_le_mul_of_nonneg_right (le_max_left _ _) hB.le
      · have h2 : stateCov (t / criticalScale R) x ≤ 8 * K ^ 2 * B :=
          (pairCov_le hβ hplus _ x).trans (hA.pair_le_ravg hβ hR1 x)
        refine h2.trans ?_
        have hnle : n ≤ (C₂ + 1) * R := max_le (by nlinarith) (by nlinarith)
        have h3 : 1 ≤ Real.exp (c₂ * (C₂ + 1)) * Real.exp (-(c₂ * n / R)) := by
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          have h4 : c₂ * n / R ≤ c₂ * (C₂ + 1) := by
            rw [div_le_iff₀ hR0, mul_assoc]
            exact mul_le_mul_of_nonneg_left hnle hc₂.le
          linarith
        calc 8 * K ^ 2 * B
            ≤ 8 * K ^ 2 * B * (Real.exp (c₂ * (C₂ + 1)) * Real.exp (-(c₂ * n / R))) :=
              le_mul_of_one_le_right (by positivity) h3
          _ = 8 * K ^ 2 * Real.exp (c₂ * (C₂ + 1)) * B * Real.exp (-(c₂ * n / R)) := by ring
          _ ≤ C₃ * B * Real.exp (-(c₂ * n / R)) := by
              have := le_max_right (16 * K * C₂) (8 * K ^ 2 * Real.exp (c₂ * (C₂ + 1)))
              gcongr
    refine hgoal.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hB.le) (hexp (min_le_right _ _))
      (Real.exp_pos _).le (by positivity)

/-- The rate of decay of a positive sequence follows from its even terms if each term is at least a
constant times the term before. -/
theorem tendsto_neg_log_div_of_even {k : ℕ → ℝ} (hk : ∀ j, 0 < k j) {c ν : ℝ} (hc : 0 < c)
    (hstep : ∀ j, c * k j ≤ k (j + 1))
    (h : Tendsto (fun i : ℕ => -Real.log (k (2 * i)) / i) atTop (𝓝 ν)) :
    Tendsto (fun j : ℕ => -Real.log (k j) / j) atTop (𝓝 (ν / 2)) := by
  set d := min c 1 with hd
  have hd0 : 0 < d := lt_min hc one_pos
  have hlogd : Real.log d ≤ 0 := Real.log_nonpos hd0.le (min_le_right _ _)
  have hlog : ∀ j, Real.log d + Real.log (k j) ≤ Real.log (k (j + 1)) := fun j => by
    rw [← Real.log_mul hd0.ne' (hk j).ne']
    refine Real.log_le_log (mul_pos hd0 (hk j)) (le_trans ?_ (hstep j))
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hk j).le
  have hhalf : Tendsto (fun j : ℕ => j / 2) atTop atTop :=
    Nat.tendsto_div_const_atTop two_ne_zero
  have hinv : Tendsto (fun j : ℕ => (1 : ℝ) / j) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hq : Tendsto (fun j : ℕ => ((j / 2 : ℕ) : ℝ) / j) atTop (𝓝 (1 / 2)) := by
    have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / 2) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h1.congr fun j => ?_
    have h2 : ⌊(1 / 2 : ℝ) * j⌋₊ = j / 2 := by
      rw [show (1 / 2 : ℝ) * j = (j : ℝ) / (2 : ℕ) by push_cast; ring, Nat.floor_div_eq_div]
    simp only [Function.comp_apply, h2]
  have hq' : Tendsto (fun j : ℕ => ((j / 2 + 1 : ℕ) : ℝ) / j) atTop (𝓝 (1 / 2)) := by
    have h1 := hq.add hinv
    rw [add_zero] at h1
    refine h1.congr fun j => ?_
    push_cast
    ring
  -- the two enclosing sequences
  have hupper : Tendsto (fun j : ℕ => -Real.log (k (2 * (j / 2))) / (j / 2 : ℕ)
      * (((j / 2 : ℕ) : ℝ) / j) + -Real.log d * (1 / j)) atTop (𝓝 (ν / 2)) := by
    have h1 := ((h.comp hhalf).mul hq).add (hinv.const_mul (-Real.log d))
    rw [mul_zero, add_zero, mul_one_div] at h1
    exact h1
  have hlower : Tendsto (fun j : ℕ => -Real.log (k (2 * (j / 2 + 1))) / (j / 2 + 1 : ℕ)
      * (((j / 2 + 1 : ℕ) : ℝ) / j) + 2 * Real.log d * (1 / j)) atTop (𝓝 (ν / 2)) := by
    have h1 := ((h.comp ((tendsto_add_atTop_nat 1).comp hhalf)).mul hq').add
      (hinv.const_mul (2 * Real.log d))
    rw [mul_zero, add_zero, mul_one_div] at h1
    exact h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with j hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hi0 : (0 : ℝ) < (j / 2 + 1 : ℕ) := by positivity
    have hle : 2 * Real.log d + Real.log (k j) ≤ Real.log (k (2 * (j / 2 + 1))) := by
      rcases Nat.even_or_odd' j with ⟨i, hi | hi⟩
      · have h1 := hlog j
        have h2 := hlog (j + 1)
        rw [show 2 * (j / 2 + 1) = j + 1 + 1 by omega]
        linarith
      · have h1 := hlog j
        rw [show 2 * (j / 2 + 1) = j + 1 by omega]
        linarith
    rw [div_mul_div_cancel₀ hi0.ne', mul_one_div, ← add_div, div_le_div_iff_of_pos_right hj0]
    linarith
  · filter_upwards [eventually_ge_atTop 2] with j hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hi0 : (0 : ℝ) < (j / 2 : ℕ) := by exact_mod_cast (by omega : 0 < j / 2)
    have hle : Real.log d + Real.log (k (2 * (j / 2))) ≤ Real.log (k j) := by
      rcases Nat.even_or_odd' j with ⟨i, hi | hi⟩
      · rw [show 2 * (j / 2) = j by omega]
        linarith
      · have h1 := hlog (2 * (j / 2))
        rwa [show 2 * (j / 2) + 1 = j by omega] at h1
    rw [div_mul_div_cancel₀ hi0.ne', mul_one_div, ← add_div, div_le_div_iff_of_pos_right hj0]
    linarith

/-- **The lattice mass (4.1).**  It exists and has order `1 / R` at the field `t / s_R`. -/
theorem axis_mass (hin : CriticalInputs Δ) (hbounds : PairBounds) : AxisMass := by
  intro t₀ t₁ ht₀ ht
  have hβ := criticalCoupling_nonneg
  have hmom := hin.limit.toZeroFieldMoments
  have hplus := tendsto_plusMean hβ hmom hin.plus
  obtain ⟨ε, K, hA⟩ := exists_avgBounds hβ hin.pair hin.ratio
  have hK := hA.K_pos hβ
  have hβ0 := hA.coupling_pos hβ
  obtain ⟨c, C, R₀, hc, hC, hb⟩ := hbounds t₀ t₁ ht₀ ht
  refine ⟨c, C, max 1 R₀, hc, hC, fun t R h0 h1 hR => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  set h := t / criticalScale R with hh
  set k : ℕ → ℝ := fun j => stateCov h (axisPoint j) with hk
  set B := ravg criticalCoupling with hB
  have hBR : 0 < B R := ravg_pos hβ hR1
  have hB1 : 0 < B 1 := ravg_pos hβ le_rfl
  -- bounds with constants that may depend on `R`
  have hlow : ∀ j : ℕ, c * (B R / (16 * K)) * Real.exp (-(C / R)) * Real.exp (-(C * j / R))
      ≤ k j := by
    intro j
    have h2 := (hb t R h0 h1 ((le_max_right _ _).trans hR) (axisPoint j)).1
    refine le_trans ?_ h2
    change _ ≤ c * B (min (siteLength (axisPoint j)) R)
      * Real.exp (-(C * siteLength (axisPoint j) / R))
    have hm1 : 1 ≤ min (siteLength (axisPoint j)) R := le_min (one_le_siteLength _) hR1
    have h3 : B R / (16 * K) ≤ B (min (siteLength (axisPoint j)) R) := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact hA.ravg_le hβ hm1 (min_le_right _ _)
    have h4 : siteLength (axisPoint j) ≤ 1 + j := by
      rw [siteLength_axisPoint]
      exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by linarith)
    have h5 : Real.exp (-(C / R)) * Real.exp (-(C * j / R))
        ≤ Real.exp (-(C * siteLength (axisPoint j) / R)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h6 : C * siteLength (axisPoint j) / R ≤ C * (1 + j) / R := by gcongr
      have h7 : C * (1 + j) / R = C / R + C * j / R := by ring
      linarith
    rw [mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h3 hc.le) h5 (by positivity)
      (mul_nonneg hc.le (ravg_pos hβ hm1).le)
  have hup : ∀ j : ℕ, k j ≤ C * (16 * K * B 1) * Real.exp (-(c * j / R)) := by
    intro j
    have h2 := (hb t R h0 h1 ((le_max_right _ _).trans hR) (axisPoint j)).2
    refine h2.trans ?_
    change C * B (min (siteLength (axisPoint j)) R)
      * Real.exp (-(c * siteLength (axisPoint j) / R)) ≤ _
    have hm1 : 1 ≤ min (siteLength (axisPoint j)) R := le_min (one_le_siteLength _) hR1
    have h3 : B (min (siteLength (axisPoint j)) R) ≤ 16 * K * B 1 := hA.ravg_le hβ le_rfl hm1
    have h4 : (j : ℝ) ≤ siteLength (axisPoint j) := by
      rw [siteLength_axisPoint]
      exact le_max_right _ _
    have h5 : Real.exp (-(c * siteLength (axisPoint j) / R)) ≤ Real.exp (-(c * j / R)) :=
      Real.exp_le_exp.mpr (by gcongr)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h3 hC.le) h5 (Real.exp_pos _).le (by positivity)
  have hpos : ∀ j, 0 < k j := fun j => lt_of_lt_of_le (by positivity) (hlow j)
  -- the even terms
  obtain ⟨ν, hν, hν1, hν2⟩ := eq_4_1_lattice_mass_proof (fun i => k (2 * i)) (fun i => hpos _)
    (fun j hj => by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact pairCov_axis_sq_le hβ hplus h i) R (2 * c) (2 * C)
    (c * (B R / (16 * K)) * Real.exp (-(C / R))) (C * (16 * K * B 1)) hR0 (by positivity)
    (by positivity) (fun i => by
      have h2 := hlow (2 * i)
      have h3 := hup (2 * i)
      push_cast at h2 h3
      constructor
      · refine le_of_eq_of_le ?_ h2
        congr 2
        ring
      · refine le_of_le_of_eq h3 ?_
        congr 2
        ring)
  have hlim := tendsto_neg_log_div_of_even hpos (neighbourConst_pos hβ0 (|h| + 6 * criticalCoupling))
    (fun j => pairCov_axis_succ hβ hplus le_rfl j) hν
  have hmass : latticeMass h = ν / 2 := hlim.limUnder_eq
  rw [hmass]
  refine ⟨hlim, ?_, ?_⟩
  · have : 2 * c / R = 2 * (c / R) := by ring
    linarith
  · have : 2 * C / R = 2 * (C / R) := by ring
    linarith

/-- **The exponent of the correlation length.**  The correlation length `1 / latticeMass h` grows
like `|h|^(-1 / y_h)` on the logarithmic scale. -/
theorem mass_exponent (hin : CriticalInputs Δ) (hmass : AxisMass) :
    Tendsto (fun h : ℝ => Real.log (1 / latticeMass h) / Real.log |h|) (𝓝[≠] 0)
      (𝓝 (-(1 / yh Δ))) := by
  have hβ := criticalCoupling_nonneg
  have hmom := hin.limit.toZeroFieldMoments
  have hplus := tendsto_plusMean hβ hmom hin.plus
  have hΔ1 := hmom.lower
  have hΔ2 := hmom.upper
  obtain ⟨c, C, R₀, hc, hC, h1⟩ := hmass 1 1 one_pos le_rfl
  have hright := thm_1_2_length_exponent_proof Δ (by linarith) (by linarith) criticalScale
    (fun R hR => blockScale_pos hβ hR) (blockScale_continuousOn hβ) (blockScale_strictMono hβ)
    (fun a ha => tendsto_blockScale_ratio hβ hmom ha) latticeMass c C hc hC (by
      filter_upwards [eventually_ge_atTop R₀] with R hR
      exact (h1 1 R (by rw [abs_one]) (by rw [abs_one]) hR).2)
  have habs : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝[>] 0) := tendsto_norm_nhdsNE_zero
  refine (hright.comp habs).neg.congr fun h => ?_
  simp only [Function.comp_apply]
  rw [latticeMass_abs hplus h, one_div |h|, Real.log_inv, div_neg, neg_neg]

end IsingMag

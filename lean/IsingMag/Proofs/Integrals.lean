-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith

/-! Stieltjes transforms of power densities and strict second-moment comparison. -/

open Real MeasureTheory Set Filter
open scoped Real

namespace IsingMag

private theorem gamma_integrable {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * exp (-(r * x))) (Ioi 0) := by
  simpa only [Real.rpow_one, neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s := a - 1) (by linarith) one_pos hr

private theorem laplace_one {r : ℝ} (hr : 0 < r) :
    (∫ t : ℝ in Ioi 0, exp (-(r * t))) = 1 / r := by
  simpa using integral_rpow_mul_exp_neg_mul_Ioi one_pos hr

/-- Insert the Laplace integral for the reciprocal, then integrate first in the
power variable. The two resulting gamma factors are complementary. -/
public theorem stieltjes_power {a z : ℝ} (ha : 0 < a) (hb : a < 1) (hz : 0 < z) :
    (∫ x : ℝ in Ioi 0, x ^ (a - 1) / (z + x)) = π * z ^ (a - 1) / sin (π * a) := by
  let f := fun x t : ℝ => x ^ (a - 1) * exp (-((z + x) * t))
  let g := fun t : ℝ => Gamma a * (t ^ ((1 - a) - 1) * exp (-(z * t)))
  have hinner (t : ℝ) :
      (fun x => f x t) = fun x => exp (-(z * t)) * (x ^ (a - 1) * exp (-(t * x))) := by
    funext x
    dsimp [f]
    rw [show -((z + x) * t) = -(z * t) + -(t * x) by ring, exp_add]
    ring
  have hvalue (t : ℝ) (ht : 0 < t) : (∫ x in Ioi 0, f x t) = g t := by
    rw [hinner t, integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi ha ht]
    dsimp [g]
    rw [one_div, Real.inv_rpow ht.le, show 1 - a - 1 = -a by ring, Real.rpow_neg ht.le]
    ring
  have hg : IntegrableOn g (Ioi 0) := (gamma_integrable (sub_pos.mpr hb) hz).const_mul _
  have hf : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff' ?_).mpr ⟨?_, ?_⟩
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry f
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change Integrable (fun x => f x t) _
      rw [hinner t]
      exact (gamma_integrable ha ht).const_mul _
    · apply hg.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← hvalue t ht]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      change f x t = ‖f x t‖
      exact (Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (exp_pos _).le)).symm
  calc
    _ = ∫ x in Ioi 0, ∫ t in Ioi 0, f x t := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
      dsimp [f]
      rw [integral_const_mul, laplace_one (add_pos hz hx), mul_one_div]
    _ = ∫ t in Ioi 0, ∫ x in Ioi 0, f x t := integral_integral_swap hf
    _ = ∫ t in Ioi 0, g t := setIntegral_congr_fun measurableSet_Ioi hvalue
    _ = _ := by
      dsimp [g]
      rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hb) hz,
        one_div, Real.inv_rpow hz.le, ← Real.rpow_neg hz.le, neg_sub,
        mul_left_comm, Real.Gamma_mul_Gamma_one_sub]
      ring

/-- The weighted transform density, with its normalization, integrated back
against the factor that removes the Stieltjes weight. -/
public theorem power_mass {a u M : ℝ} (ha : 0 < a) (hu : 0 < u) :
    (∫ x : ℝ in Icc 0 u, M * sin (π * a) / π * x ^ (a - 1)) =
      M * sin (π * a) * u ^ a / (π * a) := by
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hu.le, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.zero_rpow ha.ne']
  ring

/-- Stieltjes transform and cumulative mass of the normalized power density. -/
public theorem sec7_3_beta_integral_proof (α M : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ z, 0 < z → ∫ x in Ioi (0 : ℝ),
        M * Real.sin (Real.pi * α) / Real.pi * x ^ (α - 1) / (z + x) = M * z ^ (α - 1)) ∧
      ∀ u, 0 < u → ∫ x in Ioc (0 : ℝ) u, M * Real.sin (Real.pi * α) / Real.pi * x ^ (α - 1) =
        M * Real.sin (Real.pi * α) / (Real.pi * α) * u ^ α := by
  constructor
  · intro z hz
    have hsin : 0 < sin (π * α) := sin_pos_of_pos_of_lt_pi
      (mul_pos pi_pos hα0) (mul_lt_of_lt_one_right pi_pos hα1)
    simp_rw [mul_div_assoc, integral_const_mul, stieltjes_power hα0 hα1 hz]
    field_simp
  · intro u hu
    rw [← integral_Icc_eq_integral_Ioc, power_mass hα0 hu]
    ring

private theorem no_flat_tilt {φ : ℝ → ℝ} (hanti : AntitoneOn φ (Ioi 0))
    (hdrop : ∃ u v : ℝ, 0 < u ∧ u < v ∧ φ v < φ u) (A : ℝ) :
    ¬ (∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), φ s = A) := by
  rintro he
  obtain ⟨u, v, hu, huv, hv⟩ := hdrop
  have hleft : volume (Ioo 0 u) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hright : volume (Ioi v) ≠ 0 := by simp
  obtain ⟨x, hx, hxA⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hleft
    (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self he)
  obtain ⟨y, hy, hyA⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hright
    (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi (hu.trans huv).le) he)
  have h₁ := hanti hx.1 hu hx.2.le
  have h₂ := hanti (hu.trans huv) ((hu.trans huv).trans hy) (le_of_lt hy)
  exact hv.not_ge (h₁.trans ((hxA.trans hyA.symm).le.trans h₂))

private theorem exp_sq_moment {m : ℝ} (hm : 0 < m) :
    (∫ s : ℝ in Ioi 0, s ^ 2 * exp (-(m * s))) =
      (2 / m ^ 2) * ∫ s : ℝ in Ioi 0, exp (-(m * s)) := by
  have h₀ : (∫ s : ℝ in Ioi 0, exp (-(m * s))) = 1 / m := by
    simpa using integral_rpow_mul_exp_neg_mul_Ioi one_pos hm
  have h₂ := integral_rpow_mul_exp_neg_mul_Ioi (show (0 : ℝ) < 2 + 1 by norm_num) hm
  have hg : Gamma (2 + 1) = 2 := by
    simpa [Nat.factorial] using Gamma_nat_eq_factorial 2
  rw [hg, add_sub_cancel_right, show (2 : ℝ) + 1 = ↑(3 : ℕ) by norm_num,
    Real.rpow_natCast] at h₂
  simp_rw [Real.rpow_two] at h₂
  rw [h₂, h₀]
  ring

/-- Antitonicity and a strict drop at positive arguments yield a strict
moment comparison. Only integrability of the density itself is needed. -/
public theorem strict_second_moment {k : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hk : IntegrableOn k (Ioi 0)) (hpos : ∀ s > 0, 0 ≤ k s)
    (hanti : AntitoneOn (fun s => exp (m * s) * k s) (Ioi 0))
    (hdrop : ∃ u v : ℝ, 0 < u ∧ u < v ∧ exp (m * v) * k v < exp (m * u) * k u) :
    IntegrableOn (fun s => s ^ 2 * k s) (Ioi 0) ∧
    0 < (∫ s in Ioi 0, k s) ∧
    (∫ s in Ioi 0, s ^ 2 * k s) / (∫ s in Ioi 0, k s) < 2 / m ^ 2 := by
  let c := Real.sqrt (2 / m ^ 2)
  have hc : 0 < c := by unfold c; positivity
  have hc2 : c ^ 2 = 2 / m ^ 2 := Real.sq_sqrt (by positivity)
  let A := exp (m * c) * k c
  let ref := fun s : ℝ => A * exp (-(m * s))
  have hA : 0 ≤ A := mul_nonneg (exp_pos _).le (hpos c hc)
  have href (s : ℝ) : 0 ≤ ref s := mul_nonneg hA (exp_pos _).le
  have hi : IntegrableOn ref (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (by norm_num) one_pos hm
    simpa only [IntegrableOn, ref, neg_mul, Real.rpow_one, Real.rpow_zero, one_mul] using h.const_mul A
  have hi₂ : IntegrableOn (fun s => s ^ 2 * ref s) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (by norm_num) one_pos hm
    simpa only [IntegrableOn, ref, neg_mul, Real.rpow_one, Real.rpow_two, mul_left_comm A] using h.const_mul A
  have heq : (∫ s in Ioi 0, s ^ 2 * ref s) = c ^ 2 * ∫ s in Ioi 0, ref s := by
    dsimp [ref]
    simp_rw [mul_left_comm (_ ^ 2) A, integral_const_mul, exp_sq_moment hm, hc2]
    ring
  have hcancel (s : ℝ) : exp (m * s) * ref s = A := by
    dsimp [ref]
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  -- On opposite sides of c the two factors both change sign.
  have hcross (s : ℝ) (hs : 0 < s) :
      s ^ 2 * k s - c ^ 2 * k s ≤ s ^ 2 * ref s - c ^ 2 * ref s := by
    rw [← sub_mul, ← sub_mul]
    rcases le_total s c with h | h
    · apply mul_le_mul_of_nonpos_left _ (sub_nonpos.mpr (pow_le_pow_left₀ hs.le h 2))
      apply le_of_mul_le_mul_left _ (exp_pos (m * s))
      rw [hcancel]
      exact hanti hs hc h
    · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (pow_le_pow_left₀ hc.le h 2))
      apply le_of_mul_le_mul_left _ (exp_pos (m * s))
      rw [hcancel]
      exact hanti hc hs h
  have hk₂ : IntegrableOn (fun s => s ^ 2 * k s) (Ioi 0) := by
    apply (hi₂.add (hk.const_mul (c ^ 2))).mono'
      ((measurable_id.pow_const (2 : ℕ)).aestronglyMeasurable.mul hk.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp only [Pi.mul_apply, id_eq]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg s) (hpos s hs))]
    change s ^ 2 * k s ≤ s ^ 2 * ref s + c ^ 2 * k s
    linarith only [hcross s hs, mul_nonneg (sq_nonneg c) (href s)]
  have hle : (fun s => s ^ 2 * k s - c ^ 2 * k s) ≤ᵐ[volume.restrict (Ioi 0)]
      (fun s => s ^ 2 * ref s - c ^ 2 * ref s) :=
    (ae_restrict_mem measurableSet_Ioi).mono hcross
  have hstrict := (integral_mono_ae (hk₂.sub (hk.const_mul (c ^ 2)))
    (hi₂.sub (hi.const_mul (c ^ 2))) hle).lt_of_ne
  have hne : ¬ (fun s => s ^ 2 * k s - c ^ 2 * k s) =ᵐ[volume.restrict (Ioi 0)]
      (fun s => s ^ 2 * ref s - c ^ 2 * ref s) := by
    intro h
    apply no_flat_tilt hanti hdrop A
    filter_upwards [h, ae_restrict_mem measurableSet_Ioi, Measure.ae_ne _ c] with s hs hs0 hsc
    have hdiff : s ^ 2 - c ^ 2 ≠ 0 := by
      rw [sq_sub_sq]
      exact mul_ne_zero (add_pos (mem_Ioi.mp hs0) hc).ne' (sub_ne_zero.mpr hsc)
    rw [← sub_mul, ← sub_mul] at hs
    rw [mul_left_cancel₀ hdiff hs, hcancel]
  specialize hstrict (mt (integral_eq_iff_of_ae_le (hk₂.sub (hk.const_mul (c ^ 2)))
    (hi₂.sub (hi.const_mul (c ^ 2))) hle).mp hne)
  simp only [Pi.sub_apply, integral_sub hk₂ (hk.const_mul _), integral_sub hi₂ (hi.const_mul _),
    integral_const_mul, heq, sub_self, sub_neg] at hstrict
  have hden : 0 < ∫ s in Ioi 0, k s := by
    have hnum : 0 ≤ ∫ s in Ioi 0, s ^ 2 * k s := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg (sq_nonneg s) (hpos s hs)
    exact pos_of_mul_pos_right (hnum.trans_lt hstrict) (sq_nonneg c)
  exact ⟨hk₂, hden, (div_lt_iff₀ hden).mpr (hc2 ▸ hstrict)⟩


/-- The gap inequality makes the exponential tilt antitone. Its strict drop
also gives the strict inequality between the two lengths. -/
public theorem cor_8_2_strict_length_proof (k : ℝ → ℝ) (m : ℝ) (hm : 0 < m)
    (hk_nonneg : ∀ s, 0 < s → 0 ≤ k s) (hk_int : IntegrableOn k (Ioi 0))
    (hgap : ∀ s, 0 < s → ∀ u, 0 ≤ u → k (s + u) ≤ Real.exp (-m * u) * k s)
    (hstrict : ∃ u v : ℝ, 0 < u ∧ u < v ∧ Real.exp (m * v) * k v < Real.exp (m * u) * k u) :
    (∫ s in Ioi (0 : ℝ), s ^ 2 * k s) / (∫ s in Ioi (0 : ℝ), k s) < 2 / m ^ 2 ∧
      m * Real.sqrt ((∫ s in Ioi (0 : ℝ), s ^ 2 * k s) / (2 * ∫ s in Ioi (0 : ℝ), k s)) < 1 := by
  have hanti : AntitoneOn (fun s => exp (m * s) * k s) (Ioi 0) := by
    intro x hx y _ hxy
    have h := hgap x hx (y - x) (sub_nonneg.mpr hxy)
    rw [add_sub_cancel] at h
    calc
      _ ≤ exp (m * y) * (exp (-m * (y - x)) * k x) :=
        mul_le_mul_of_nonneg_left h (exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← exp_add, show m * y + -m * (y - x) = m * x by ring]
  obtain ⟨_, _, h⟩ := strict_second_moment hm hk_int hk_nonneg hanti hstrict
  refine ⟨h, ?_⟩
  rw [mul_comm, ← lt_div_iff₀ hm, Real.sqrt_lt' (by positivity), div_pow, one_pow,
    mul_comm (2 : ℝ) (∫ s in Ioi (0 : ℝ), k s), ← div_div, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
  convert h using 1
  ring

end IsingMag

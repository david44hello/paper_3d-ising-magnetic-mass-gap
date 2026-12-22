-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Definitions
public import IsingMag.Paper.MagneticLength
import IsingMag.Lattice.CovarianceMeasure
import IsingMag.Proofs.Magnetic

/-!
# Corollary 7.1 for the critical Ising model on `ℤ³`

Amplitude ratios.  The hypotheses are printed results of T. C. Huang, Hexagon 2612.02399v1, on the
model at its critical coupling.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingMag

/-- **Corollary 7.1.**  Given the printed results in the hypotheses, there are the amplitude `M > 0`
of the magnetization, `b_R m(1 / s_R) → M` (the constant of (1.4)), the gap `m₁ = m(1) > 0` of
`Φ_1`, and exactly one translation-reduced covariance measure `Γ` of `Φ_1`.  Its mass is `M p`, its
second moment is finite and positive, and

* `h m(h) ξ_exp(h)³ → M / m(1)³` as `h ↓ 0`;
* `ξ₂(h) / ξ_exp(h) → m(1) (∫ |v|² dΓ(v) / (6 M p)) ^ (1/2) ∈ (0, ∞)` as `h ↓ 0`. -/
theorem amplitude_ratios (Δ : ℝ)
    (hlimit : ZeroFieldLimit criticalCorr Δ)
    (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hpair : PairAverageBound criticalCorr) (hratio : AverageRatioBound criticalCorr)
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hosc : OscillationBound criticalCoupling (cubeAverage criticalCorr)) :
    ∃ (M m₁ : ℝ) (Γ : Measure Space), 0 < M ∧ 0 < m₁ ∧
      Tendsto (fun R => bScale criticalScale R * stateMagnetization (1 / criticalScale R)) atTop
        (𝓝 M) ∧
      HasMassGap (magneticLimit 1) m₁ ∧
      IsCovarianceMeasure (magneticLimit 1) Γ ∧
      (∀ Γ' : Measure Space, IsCovarianceMeasure (magneticLimit 1) Γ' → Γ' = Γ) ∧
      Γ.real univ = M * pExp Δ ∧
      Integrable (fun v : Space => ‖v‖ ^ 2) Γ ∧ 0 < ∫ v : Space, ‖v‖ ^ 2 ∂Γ ∧
      Tendsto (fun h : ℝ => h * stateMagnetization h * expLength h ^ 3) (𝓝[>] 0)
        (𝓝 (M / m₁ ^ 3)) ∧
      Tendsto (fun h : ℝ => secondMomentLength h / expLength h) (𝓝[>] 0)
        (𝓝 (m₁ * √((∫ v : Space, ‖v‖ ^ 2 ∂Γ) / (6 * (M * pExp Δ))))) := by
  have hin : CriticalInputs Δ := ⟨hlimit, hplus, hpair, hratio, hodds, hosc⟩
  have hβ := criticalCoupling_nonneg
  have hzero := hlimit.toZeroFieldMoments
  have hΔ1 := hzero.lower
  have hΔ2 := hzero.upper
  have hbounds := pair_bounds hin (pair_decay hin)
  have hs_pos : ∀ R, 1 ≤ R → 0 < criticalScale R := fun R hR => blockScale_pos hβ hR
  have hs_cont : ContinuousOn criticalScale (Ici 1) := blockScale_continuousOn hβ
  have hs_mono : StrictMonoOn criticalScale (Ici 1) := blockScale_strictMono hβ
  have hs_rv : ∀ a, 0 < a → Tendsto (fun R => criticalScale (a * R) / criticalScale R) atTop
      (𝓝 (a ^ yh Δ)) := fun a ha => tendsto_blockScale_ratio hβ hzero ha
  have hy : 0 < yh Δ := by
    change 0 < 3 - Δ
    linarith
  have hp : 0 < pExp Δ := div_pos (by linarith) hy
  -- the magnetization and the susceptibility
  obtain ⟨M, hM, hmag, hsus⟩ := tendsto_susceptibility hβ hzero hplus
  have hmag' : Tendsto (fun R => bScale criticalScale R * stateMagnetization (1 / criticalScale R))
      atTop (𝓝 M) := hmag.congr fun R =>
    congrArg (bScale criticalScale R * ·)
      (stateExpect_spin hβ (critical_plusMean hin) (1 / criticalScale R) 0).symm
  have hmass : Tendsto (fun R : ℝ => R ^ 3 / criticalScale R ^ 2 * unitSum R) atTop
      (𝓝 (M * pExp Δ)) := hsus.congr fun R => by
    change bScale criticalScale R / criticalScale R * unitSum R = _
    rw [bScale, div_div, sq]
  -- the gap and the lattice mass
  obtain ⟨-, -, m₁, hm₁, hgap⟩ := magnetic_length Δ hlimit hplus hpair hratio hodds hosc
  obtain ⟨hgap1, hlat, -⟩ := hgap 1 one_ne_zero
  rw [abs_one, Real.one_rpow, one_mul] at hgap1 hlat
  -- the covariance measure
  obtain ⟨Γ, hΓ, huniq, hΓ1, hΓ2, hΓ3, hΓ4⟩ :=
    covariance_measure hin (moment_convergence hin) hbounds (mul_pos hM hp) hmass
  refine ⟨M, m₁, Γ, hM, hm₁, hmag', hgap1, hΓ, huniq, hΓ1, hΓ2, hΓ3, ?_, ?_⟩
  · exact cor_7_1_amplitude_proof Δ (by linarith) (by linarith) criticalScale hs_pos hs_cont hs_mono
      hs_rv stateMagnetization M hmag' latticeMass m₁ hm₁ hlat
  · refine from_scale hy hs_pos hs_cont hs_mono hs_rv ?_
    have hroot := (Real.continuous_sqrt.tendsto _).comp (hΓ4.div_const 6)
    have hlim : (∫ v : Space, ‖v‖ ^ 2 ∂Γ) / (M * pExp Δ) / 6
        = (∫ v : Space, ‖v‖ ^ 2 ∂Γ) / (6 * (M * pExp Δ)) := by
      rw [div_div, mul_comm 6]
    rw [hlim] at hroot
    refine (hlat.mul hroot).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with R hR
    have hR0 : 0 < R := by linarith
    have hnorm : ∀ x : Site, ‖scaled 1 x‖ ^ 2 = R ^ 2 * ‖scaled R x‖ ^ 2 := fun x => by
      rw [norm_scaled_sq, norm_scaled_sq]
      field_simp
    have hsum : ∑' x : Site, ‖scaled 1 x‖ ^ 2 * stateCov (1 / criticalScale R) x
        = R ^ 2 * ∑' x : Site, ‖scaled R x‖ ^ 2 * unitCov R x := by
      rw [← tsum_mul_left]
      refine tsum_congr fun x => ?_
      rw [hnorm, mul_assoc]
      rfl
    have hsecond : secondMomentLength (1 / criticalScale R)
        = R * √((∑' x : Site, ‖scaled R x‖ ^ 2 * unitCov R x) / unitSum R / 6) := by
      rw [secondMomentLength, hsum]
      change √(_ / (6 * unitSum R)) = _
      rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR0.le, div_div, mul_comm 6]
    rw [hsecond, expLength, div_div_eq_mul_div, div_one]
    simp only [Function.comp_apply]
    ring

end IsingMag

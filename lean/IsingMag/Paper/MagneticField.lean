-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Definitions
public import IsingMag.Lattice.LimitLaw
public import IsingMag.Lattice.MassGap
public import IsingMag.Lattice.PairBounds
public import IsingMag.Lattice.UniformMixing

/-!
# Theorem 1.1 for the critical Ising model on `ℤ³`

The magnetic scaling limit of the spin field.  The hypotheses are printed results of T. C. Huang,
Hexagon 2612.02399v1, on the model at its critical coupling.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate

namespace IsingMag

/-- **Theorem 1.1 (Magnetic field).**  Given the printed results in the hypotheses, for the
nearest-neighbour Ising model on `ℤ³` at the critical coupling:

* for every real field `h` the laws of growing cubes converge to one infinite-volume state `P_h`,
  for all boundary values in `[-1, 1]`;
* for every real `t` the law of `X_R` in the state at the field `h = t / s_R` converges, as
  `R → ∞`, to a law `Φ_t` on tempered distributions, and `Φ_t` is the only limit;
* all joint moments of Schwartz tests converge, and so do all connected correlations;
* the moments of `Φ_0` are the zero-field limits;
* `Φ_t` is invariant under all Euclidean motions, reflection positive and not Gaussian;
* there is `m₁ > 0` such that for every `t ≠ 0` the time evolution of `Φ_t` has a simple vacuum and
  the gap `|t| ^ (1 / y_h) m₁`. -/
theorem magnetic_field (Δ : ℝ)
    (hlimit : ZeroFieldLimit criticalCorr Δ)
    (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hpair : PairAverageBound criticalCorr) (hratio : AverageRatioBound criticalCorr)
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hosc : OscillationBound criticalCoupling (cubeAverage criticalCorr)) :
    -- one infinite-volume state for all boundary values
    (∀ h : ℝ, ∀ τ : ℕ → Site → ℝ, (∀ n x, |τ n x| ≤ 1) →
      Tendsto (fun n => boxLaw criticalCoupling (cube n)
        fun x => h + boundaryField criticalCoupling (cube n) (τ n) x) atTop (𝓝 (criticalState h))) ∧
    -- convergence in law to a unique limit
    (∀ t : ℝ, Tendsto (fun R : ℝ => magneticLaw R t) atTop (𝓝 (magneticLimit t)) ∧
      ∀ Q : ProbabilityMeasure TemperedField,
        Tendsto (fun R : ℝ => magneticLaw R t) atTop (𝓝 Q) → Q = magneticLimit t) ∧
    -- all joint moments
    (∀ (t : ℝ) (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
      Integrable (fun ω : TemperedField => ∏ i, ω (f i)) (magneticLimit t : Measure TemperedField) ∧
      Tendsto (fun R : ℝ => ∫ ω : TemperedField, ∏ i, ω (f i) ∂(magneticLaw R t)) atTop
        (𝓝 (∫ ω : TemperedField, ∏ i, ω (f i) ∂(magneticLimit t)))) ∧
    -- all connected correlations
    (∀ (t : ℝ) (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
      Tendsto (fun R : ℝ => jointCumulant (magneticLaw R t : Measure TemperedField)
          fun (i : Fin k) (ω : TemperedField) => ω (f i)) atTop
        (𝓝 (jointCumulant (magneticLimit t : Measure TemperedField)
          fun (i : Fin k) (ω : TemperedField) => ω (f i)))) ∧
    -- the limit at zero field is the given one
    (∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
      Tendsto (fun R : ℝ => latticeMoment criticalCorr R fun i => ⇑(f i)) atTop
        (𝓝 (∫ ω : TemperedField, ∏ i, ω (f i) ∂(magneticLimit 0)))) ∧
    -- Euclidean invariance
    (∀ (t : ℝ) (g : Space ≃ᵃⁱ[ℝ] Space),
      (magneticLimit t : Measure TemperedField).map (pullField g) = magneticLimit t) ∧
    -- reflection positivity
    (∀ (t : ℝ) (F : TemperedField → ℂ), IsHalfSpaceCylinder F →
      0 ≤ (∫ ω, conj (F (pullField timeReflection ω)) * F ω ∂(magneticLimit t)).re ∧
        (∫ ω, conj (F (pullField timeReflection ω)) * F ω ∂(magneticLimit t)).im = 0) ∧
    -- not Gaussian
    (∀ t : ℝ, ∃ f : 𝓢(Space, ℝ), ∀ (a : ℝ) (v : NNReal),
      (magneticLimit t : Measure TemperedField).map (fun ω => ω f)
        ≠ ProbabilityTheory.gaussianReal a v) ∧
    -- simple vacuum and gap
    ∃ m₁ : ℝ, 0 < m₁ ∧ ∀ t : ℝ, t ≠ 0 →
      HasMassGap (magneticLimit t) (|t| ^ (1 / yh Δ) * m₁) := by
  have hin : CriticalInputs Δ := ⟨hlimit, hplus, hpair, hratio, hodds, hosc⟩
  have hlaw := law_convergence hin
  have hmom := moment_convergence hin
  have heuc := euclidean_invariance hin
  have hbounds := pair_bounds hin (pair_decay hin)
  refine ⟨fun h τ _ => tendsto_boxLaw_boundary criticalCoupling_nonneg hin.basic.1 (fun _ => h) τ,
    fun t => ⟨hlaw t (fun _ => t) tendsto_const_nhds, law_unique hin t⟩,
    fun t k f => ⟨(hmom t k f).1, (hmom t k f).2 (fun _ => t) tendsto_const_nhds⟩,
    cumulant_convergence hin, zero_field_moments hin, heuc, reflection_positivity hin hlaw,
    not_gaussian hin, exists_mass_gap hin hlaw hmom heuc (dilation hin) (spin_reversal hin) hbounds⟩

end IsingMag

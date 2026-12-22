-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Finite
public import IsingMag.Lattice.Riemann
public import IsingMag.Definitions

/-!
# The intermediate results between the parts of the proof of Theorems 1.1 and 1.2

* `CriticalInputs`: the printed results on the critical model, collected.
* `PairDecay`: exponential decay of the pair covariance beyond the magnetic scale, a consequence of
  (1.2) for two single sites.
* `PairBounds`: (1.3).
* `AxisMass`: the inverse correlation length along an axis exists and has order `1 / R`.
* `LawConvergence`, `MomentConvergence`: the laws of `X_R` and their moments converge.
* `dilateField b`: the action of the dilation `x ↦ b x` on distributions.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate

namespace IsingMag

/-- The printed results on the critical model that all main theorems but Theorem 1.3 use.
Theorem 1.3 uses a part of `limit` and `plus`. -/
structure CriticalInputs (Δ : ℝ) : Prop where
  limit : ZeroFieldLimit criticalCorr Δ
  plus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling)
  pair : PairAverageBound criticalCorr
  ratio : AverageRatioBound criticalCorr
  odds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr)
  oscillation : OscillationBound criticalCoupling (cubeAverage criticalCorr)

/-- Decay of the pair covariance beyond the magnetic scale, uniformly for `|t|` in a compact interval
of `(0, ∞)`. -/
def PairDecay : Prop :=
  ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ ≤ t₁ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ t R : ℝ, t₀ ≤ |t| → |t| ≤ t₁ → 1 ≤ R → ∀ x : Site, C * R ≤ ‖x‖ →
      |stateCov (t / criticalScale R) x|
        ≤ C * realAverage criticalCorr R * Real.exp (-(c * ‖x‖ / R))

/-- The two-sided bounds (1.3). -/
def PairBounds : Prop :=
  ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ ≤ t₁ → ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧
    ∀ t R : ℝ, t₀ ≤ |t| → |t| ≤ t₁ → R₀ ≤ R → ∀ x : Site,
      c * realAverage criticalCorr (min (max 1 ‖x‖) R) * Real.exp (-(C * max 1 ‖x‖ / R))
          ≤ stateCov (t / criticalScale R) x ∧
        stateCov (t / criticalScale R) x
          ≤ C * realAverage criticalCorr (min (max 1 ‖x‖) R)
            * Real.exp (-(c * max 1 ‖x‖ / R))

/-- The inverse correlation length along an axis exists and has order `1 / R`. -/
def AxisMass : Prop :=
  ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ ≤ t₁ → ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧
    ∀ t R : ℝ, t₀ ≤ |t| → |t| ≤ t₁ → R₀ ≤ R →
      Tendsto (fun j : ℕ => -Real.log (stateCov (t / criticalScale R) (axisPoint j)) / j) atTop
        (𝓝 (latticeMass (t / criticalScale R))) ∧
      c / R ≤ latticeMass (t / criticalScale R) ∧ latticeMass (t / criticalScale R) ≤ C / R

/-- The laws of `X_R` converge to the limit law, also when the parameter depends on `R` and tends to
`t`. -/
def LawConvergence : Prop :=
  ∀ (t : ℝ) (s : ℝ → ℝ), Tendsto s atTop (𝓝 t) →
    Tendsto (fun R : ℝ => magneticLaw R (s R)) atTop (𝓝 (magneticLimit t))

/-- All joint moments of Schwartz tests are finite and converge, also when the parameter depends on
`R` and tends to `t`. -/
def MomentConvergence : Prop :=
  ∀ (t : ℝ) (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
    Integrable (fun ω : TemperedField => ∏ i, ω (f i)) (magneticLimit t : Measure TemperedField) ∧
    ∀ s : ℝ → ℝ, Tendsto s atTop (𝓝 t) →
      Tendsto (fun R : ℝ => ∫ ω : TemperedField, ∏ i, ω (f i) ∂(magneticLaw R (s R))) atTop
        (𝓝 (∫ ω : TemperedField, ∏ i, ω (f i) ∂(magneticLimit t)))

/-- Invariance of the limit laws under all Euclidean motions. -/
def EuclideanInvariance : Prop :=
  ∀ (t : ℝ) (g : Space ≃ᵃⁱ[ℝ] Space),
    (magneticLimit t : Measure TemperedField).map (pullField g) = magneticLimit t

theorem dilation_temperate (b : ℝ) : Function.HasTemperateGrowth fun x : Space => b • x :=
  (b • ContinuousLinearMap.id ℝ Space).hasTemperateGrowth

theorem dilation_antilipschitz {b : ℝ} (hb : 0 < b) :
    AntilipschitzWith (Real.toNNReal b⁻¹) fun x : Space => b • x :=
  AntilipschitzWith.of_le_mul_dist fun x y => by
    rw [dist_smul₀, Real.coe_toNNReal _ (by positivity), Real.norm_eq_abs, abs_of_pos hb,
      ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]

/-- The test function `x ↦ f (x / b)` for `b > 0`. -/
noncomputable def dilateTest (b : ℝ) : 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ) :=
  if hb : 0 < b⁻¹ then
    SchwartzMap.compCLMOfAntilipschitz ℝ (dilation_temperate b⁻¹) (dilation_antilipschitz hb)
  else 0

/-- The distribution `f ↦ T (f (· / b))`. -/
noncomputable def dilateField (b : ℝ) (T : TemperedField) : TemperedField :=
  PointwiseConvergenceCLM.precomp ℝ (dilateTest b) T

/-- The scaling (5.4): `b ^ (-y_h) Φ_t (f (· / b))` has the law of `Φ_{b ^ y_h t}(f)`. -/
def Dilation (Δ : ℝ) : Prop :=
  ∀ t b : ℝ, 0 < b →
    (magneticLimit t : Measure TemperedField).map (fun T => b ^ (-yh Δ) • dilateField b T)
      = magneticLimit (b ^ yh Δ * t)

/-- Spin reversal sends `Φ_t` to `Φ_{-t}`. -/
def SpinReversal : Prop :=
  ∀ t : ℝ, (magneticLimit t : Measure TemperedField).map (fun T => -T) = magneticLimit (-t)

/-- Reflection positivity of the limit laws. -/
def ReflectionPositivity : Prop :=
  ∀ (t : ℝ) (F : TemperedField → ℂ), IsHalfSpaceCylinder F →
    0 ≤ (∫ ω, conj (F (pullField timeReflection ω)) * F ω ∂(magneticLimit t)).re ∧
      (∫ ω, conj (F (pullField timeReflection ω)) * F ω ∂(magneticLimit t)).im = 0

end IsingMag

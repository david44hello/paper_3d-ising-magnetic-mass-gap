-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.Steps
public import IsingMag.Lattice.MomentBound

/-!
# The intermediate results between the parts of the proof of Proposition 8.1

* `scaledMoment R t z B`: `b_R ^ |B|` times the mean of the product of the spins at `z i`, `i ∈ B`, in
  the state at the field `t / s_R`.
* `scaledCumulant R t z`: `b_R ^ n` times the joint cumulant of the spins at `z 0, …, z (n - 1)`.
* `PointConvergence`: the scaled moments converge at distinct points.
* `CumulantDecay`: the scaled cumulants decay exponentially in the diameter over `R`.
* `CumulantSum`: the derivatives of the magnetization are sums of cumulants.
* `PointDensity`: the scaled cumulants converge at distinct points to a density of the cumulants of
  the limit field.
* `WeightedLimit`: with the first point at the origin this convergence holds in `L¹` with an
  exponential weight.
* `CellIntegral`: integrals of functions of the sites `⌊R y i⌋` are sums over the lattice.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-- The sites `⌊R x i⌋`. -/
noncomputable def latticeTuple (R : ℝ) {n : ℕ} (x : Fin n → Space) : Fin n → Site :=
  fun i => latticePoint R (x i)

/-- The scaled moment of the spins at the sites `z i` with `i ∈ B`. -/
noncomputable def scaledMoment (R t : ℝ) {n : ℕ} (z : Fin n → Site) (B : Finset (Fin n)) : ℝ :=
  bScale criticalScale R ^ B.card *
    ∫ σ, ∏ i ∈ B, spin (σ (z i)) ∂(criticalState (t / criticalScale R) : Measure (Site → Bool))

/-- The scaled cumulant of the spins at the sites `z i`. -/
noncomputable def scaledCumulant (R t : ℝ) {n : ℕ} (z : Fin n → Site) : ℝ :=
  bScale criticalScale R ^ n *
    jointCumulant (criticalState (t / criticalScale R) : Measure (Site → Bool))
      fun (i : Fin n) (σ : Site → Bool) => spin (σ (z i))

theorem pointCumulant_eq (R t : ℝ) {n : ℕ} (x : Fin n → Space) :
    pointCumulant R t x = scaledCumulant R t (latticeTuple R x) := rfl

/-- The scaled moments converge locally uniformly at distinct points to continuous functions. -/
def PointConvergence : Prop :=
  ∀ t : ℝ, 0 < t → ∀ n : ℕ, ∃ S : Finset (Fin n) → (Fin n → Space) → ℝ, ∀ B,
    ContinuousOn (S B) {x | Function.Injective x} ∧
    TendstoLocallyUniformlyOn
      (fun (R : ℝ) (x : Fin n → Space) => scaledMoment R t (latticeTuple R x) B) (S B) atTop
      {x | Function.Injective x}

/-- For all `R ≥ R₀` the scaled cumulants decay exponentially in the distance over `R` of any two of the
sites, with the pairing weight as a factor. -/
def CumulantDecay : Prop :=
  ∀ t : ℝ, 0 < t → ∀ n : ℕ, ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
    ∀ (z : Fin n → Site) (i j : Fin n),
      |scaledCumulant R t z|
        ≤ C * Real.exp (-(c * ‖z i - z j‖ / R)) * pairingWeight R z Finset.univ

/-- The derivatives of the magnetization are absolutely convergent sums of cumulants. -/
def CumulantSum : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ h : ℝ, 0 < h →
    HasSum (fun z : Fin k → Site => jointCumulant (criticalState h : Measure (Site → Bool))
      fun (i : Fin (k + 1)) (σ : Site → Bool) => spin (σ ((Fin.cons 0 z : Fin (k + 1) → Site) i)))
      (iteratedDeriv k stateMagnetization h)

/-- The scaled cumulants converge locally uniformly at distinct points to a continuous function, which
is the density of the joint cumulants of the limit field on Schwartz functions. -/
def PointDensity : Prop :=
  ∀ t : ℝ, 0 < t → ∀ n : ℕ, 2 ≤ n → ∃ U : (Fin n → Space) → ℝ,
    ContinuousOn U {x | Function.Injective x} ∧
    TendstoLocallyUniformlyOn (fun (R : ℝ) (x : Fin n → Space) => pointCumulant R t x) U atTop
      {x | Function.Injective x} ∧
    ∀ f : Fin n → 𝓢(Space, ℝ),
      Integrable (fun x : Fin n → Space => (∏ i, f i (x i)) * U x) ∧
      ∫ x : Fin n → Space, (∏ i, f i (x i)) * U x
        = jointCumulant (magneticLimit t : Measure TemperedField)
            fun (i : Fin n) (ω : TemperedField) => ω (f i)

/-- A limit at distinct points is also a limit in `L¹` with an exponential weight, if the first point
stands at the origin. -/
def WeightedLimit : Prop :=
  ∀ t : ℝ, 0 < t → ∀ k : ℕ, 1 ≤ k → ∀ U : (Fin (k + 1) → Space) → ℝ,
    TendstoLocallyUniformlyOn (fun (R : ℝ) (x : Fin (k + 1) → Space) => pointCumulant R t x) U atTop
      {x | Function.Injective x} →
    ∃ c : ℝ, 0 < c ∧
      Integrable (fun y : Fin k → Space =>
        U (Fin.cons (0 : Space) y : Fin (k + 1) → Space) * Real.exp (c * ‖y‖)) ∧
      Tendsto (fun R : ℝ => ∫⁻ y : Fin k → Space, ENNReal.ofReal
        (|pointCumulant R t (Fin.cons (0 : Space) y : Fin (k + 1) → Space)
            - U (Fin.cons (0 : Space) y : Fin (k + 1) → Space)| * Real.exp (c * ‖y‖))) atTop (𝓝 0)

/-- The integral of a summable function of the sites `⌊R y i⌋`. -/
def CellIntegral : Prop :=
  ∀ (k : ℕ) (R : ℝ), 1 ≤ R → ∀ G : (Fin k → Site) → ℝ, Summable G →
    ∫ y : Fin k → Space, G (latticeTuple R y) = (∑' z, G z) / R ^ (3 * k)

end IsingMag

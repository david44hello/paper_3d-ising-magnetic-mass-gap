-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Any Magnetic Field Opens a 3D Ising Mass Gap and Pins Down Critical Exponents

The definitions and the statements of the main results, with Mathlib as the only import: Theorems 1.1
to 1.3, Propositions 6.1 and 8.1, Corollaries 7.1 and 8.2.

The hypotheses are printed results of T. C. Huang, Hexagon 2612.02399v1, on the model at its
critical coupling: `ZeroFieldMoments`, `ZeroFieldLimit`, `PlusBoundaryBound`, `PairAverageBound`,
`AverageRatioBound`, `ConditionalOdds` and `OscillationBound`.  No hypothesis is a result of the
paper itself.

Conventions of Lean: `limUnder` has an arbitrary value if there is no limit.  A sum or an integral
that does not converge is `0`, and so are `x / 0`, `log 0` and the supremum of an unbounded set.  The
comments describe the case in which the limits, sums and quotients exist.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace

namespace IsingMag

/-! ### Finite Ising models -/

/-- The value `±1` of a Boolean spin. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

section Finite

variable {V : Type*} [Fintype V]

/-- The exponent of the Gibbs weight.  For a symmetric `J` with zero diagonal, half of the
double sum over ordered pairs counts every unordered pair of vertices once. -/
noncomputable def interaction (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : ℝ :=
  (1 / 2) * ∑ u, ∑ v, J u v * (spin (σ u) * spin (σ v)) + ∑ u, g u * spin (σ u)

/-- The unnormalized Gibbs weight of a configuration. -/
noncomputable def weight (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : ℝ :=
  Real.exp (interaction J g σ)

variable [DecidableEq V]

/-- The partition function. -/
noncomputable def partitionFn (J : V → V → ℝ) (g : V → ℝ) : ℝ := ∑ σ : V → Bool, weight J g σ

omit [DecidableEq V] in
theorem weight_pos (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : 0 < weight J g σ :=
  Real.exp_pos _

theorem partitionFn_pos (J : V → V → ℝ) (g : V → ℝ) : 0 < partitionFn J g :=
  Finset.sum_pos (fun σ _ => weight_pos J g σ) Finset.univ_nonempty

/-- The Gibbs expectation of an observable. -/
noncomputable def gibbsMean (J : V → V → ℝ) (g : V → ℝ) (F : (V → Bool) → ℝ) : ℝ :=
  (∑ σ : V → Bool, weight J g σ * F σ) / partitionFn J g

/-- The mean of the spin at `x`. -/
noncomputable def spinMean (J : V → V → ℝ) (g : V → ℝ) (x : V) : ℝ :=
  gibbsMean J g (fun σ => spin (σ x))

end Finite

/-! ### The cubic lattice -/

/-- The sites of the cubic lattice. -/
abbrev Site := Fin 3 → ℤ

/-- Nearest neighbours: the absolute coordinate differences add up to one. -/
def Adjacent (u v : Site) : Prop := ∑ i, |u i - v i| = 1

instance (u v : Site) : Decidable (Adjacent u v) := inferInstanceAs (Decidable (_ = _))

/-- The nearest-neighbour coupling of strength `β`. -/
def coupling (β : ℝ) (u v : Site) : ℝ := if Adjacent u v then β else 0

/-- The nearest neighbours of a site. -/
def neighbours (v : Site) : Finset Site :=
  (Fintype.piFinset fun i => Finset.Icc (v i - 1) (v i + 1)).filter (Adjacent v)

/-- The sites at maximum distance less than `r` from `x`. -/
def openCube (x : Site) (r : ℕ) : Finset Site :=
  Fintype.piFinset fun i => Finset.Ioo (x i - r) (x i + r)

/-- The sites of maximum norm at most `n`. -/
def cube (n : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

/-- The field that spins with values `τ` outside `Λ` exert on a site of `Λ`. -/
def boundaryField (β : ℝ) (Λ : Finset Site) (τ : Site → ℝ) (v : Site) : ℝ :=
  β * ∑ u ∈ neighbours v \ Λ, τ u

/-- A configuration on `Λ`, continued by plus spins. -/
def extend (Λ : Finset Site) (σ : Λ → Bool) (x : Site) : Bool :=
  if h : x ∈ Λ then σ ⟨x, h⟩ else true

/-- The Gibbs expectation in the finite box `Λ` under the external field `g`.  The box has a free
boundary.  A boundary condition `τ` enters through the field `boundaryField β Λ τ`. -/
noncomputable def boxExpect (β : ℝ) (Λ : Finset Site) (g : Site → ℝ)
    (F : (Site → Bool) → ℝ) : ℝ :=
  gibbsMean (fun u v : Λ => coupling β u v) (fun u : Λ => g u) (fun σ => F (extend Λ σ))

/-- The mean of the spin at `x` in the finite free box `Λ` under the external field `g`.  For `x`
outside `Λ` the value is `1`.  Spins outside `Λ` do not act on the box. -/
noncomputable def boxMean (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (x : Site) : ℝ :=
  boxExpect β Λ g (fun σ => spin (σ x))

/-- The mean of the central spin at zero field when all spins at maximum distance `r` are plus. -/
noncomputable def plusMean (β : ℝ) (r : ℕ) : ℝ :=
  boxMean β (openCube 0 r) (boundaryField β (openCube 0 r) fun _ => 1) 0

/-- The critical coupling: the infimum of the couplings `β ≥ 0` at which the mean of the central
spin with plus boundary stays away from zero as the box grows. -/
noncomputable def criticalCoupling : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ ∃ c > 0, ∀ r, c ≤ plusMean β r}

/-- The correlation of the spins at the sites `z 0, …, z (k - 1)` in infinite volume at zero field,
as the limit over growing free cubes.  Sites may repeat. -/
noncomputable def stateCorr (β : ℝ) (k : ℕ) (z : Fin k → Site) : ℝ :=
  limUnder atTop fun n => boxExpect β (cube n) 0 fun σ => ∏ i, spin (σ (z i))

/-! ### The smeared spin -/

/-- Euclidean space `ℝ³`. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The point `z / R`. -/
noncomputable def scaled (R : ℝ) (z : Site) : Space := WithLp.toLp 2 fun i => (z i : ℝ) / R

/-- The profile `g(x) = exp (-|x|²)` of (1.1). -/
noncomputable def gauss (x : Space) : ℝ := Real.exp (-‖x‖ ^ 2)

/-- The scale `s_R` of (1.1): the square root of the sum of `g(z / R) g(z' / R)` times the pair
correlation of `z` and `z'`.  For the zero-field correlations, where every spin has mean zero, this
sum is the variance of `∑ g(z / R) σ_z`. -/
noncomputable def blockScale (corr : (k : ℕ) → (Fin k → Site) → ℝ) (R : ℝ) : ℝ :=
  √(∑' z : Site × Site, gauss (scaled R z.1) * gauss (scaled R z.2) * corr 2 ![z.1, z.2])

/-- The joint moment of `X_R(f 0), …, X_R(f (k - 1))`, where
`X_R(f) = s_R⁻¹ ∑ f(z / R) σ_z` as in (1.1). -/
noncomputable def latticeMoment (corr : (k : ℕ) → (Fin k → Site) → ℝ) (R : ℝ) {k : ℕ}
    (f : Fin k → Space → ℝ) : ℝ :=
  (blockScale corr R)⁻¹ ^ k * ∑' z : Fin k → Site, (∏ i, f i (scaled R (z i))) * corr k z

/-- The average `A_r = r⁻³ ∑_{|x| ≤ r} G(x)` of the pair function, for `r ≥ 1`. -/
noncomputable def cubeAverage (corr : (k : ℕ) → (Fin k → Site) → ℝ) (r : ℕ) : ℝ :=
  (∑ x ∈ cube r, corr 2 ![0, x]) / (r : ℝ) ^ 3

/-! ### Pressure and zeros -/

/-- The logarithm of the partition function of the free cube of radius `n` per site, at the
constant field `h`. -/
noncomputable def pressureBox (β : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  Real.log (partitionFn (fun u v : cube n => coupling β u v) fun _ => h) / (cube n).card

/-- The partition polynomial of the free box `Λ` in the variable `w = exp (-2 h)`: the coefficient
of `w ^ j` collects the configurations with `j` minus spins. -/
noncomputable def zeroPolynomial (β : ℝ) (Λ : Finset Site) : Polynomial ℂ :=
  ∑ σ : Λ → Bool, Polynomial.monomial (Finset.univ.filter fun v => σ v = false).card
    ((weight (fun u v : Λ => coupling β u v) (fun _ => 0) σ : ℝ) : ℂ)

/-- The average of `F ((1 - Re w) / 2)` over the roots `w` of the partition polynomial, counted with
multiplicity.  For a root `w = exp (-2 i θ)` on the unit circle this is `F (sin² θ)`. -/
noncomputable def zeroAverage (β : ℝ) (Λ : Finset Site) (F : ℝ → ℝ) : ℝ :=
  ((zeroPolynomial β Λ).roots.map fun w => F ((1 - w.re) / 2)).sum / Λ.card

/-! ### The critical model at zero field -/

/-- The zero-field correlations of the critical model. -/
noncomputable def criticalCorr : (k : ℕ) → (Fin k → Site) → ℝ := stateCorr criticalCoupling

/-- The scale `s_R` of (1.1) for the critical model. -/
noncomputable def criticalScale : ℝ → ℝ := blockScale criticalCorr

/-! ### The infinite-volume state in a magnetic field -/

/-- The probabilities `weight σ / partition function` add up to one. -/
theorem isProbabilityMeasure_boxSum (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) :
    IsProbabilityMeasure (∑ σ : Λ → Bool,
      ENNReal.ofReal (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u) σ
        / partitionFn (fun u v : Λ => coupling β u v) fun u : Λ => g u) •
      Measure.dirac (extend Λ σ)) := by
  refine ⟨?_⟩
  have hZ := partitionFn_pos (fun u v : Λ => coupling β u v) fun u : Λ => g u
  simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ => div_nonneg (weight_pos _ _ σ).le hZ.le,
    ← Finset.sum_div]
  change ENNReal.ofReal (partitionFn _ _ / partitionFn _ _) = 1
  rw [div_self hZ.ne', ENNReal.ofReal_one]

/-- The Gibbs law of the free box `Λ` in the external field `g`: the configuration `σ` of the box
has probability `weight σ / partition function`.  The spins outside the box are set to plus and do
not act on it. -/
noncomputable def boxLaw (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) :
    ProbabilityMeasure (Site → Bool) :=
  ⟨∑ σ : Λ → Bool,
      ENNReal.ofReal (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u) σ
        / partitionFn (fun u v : Λ => coupling β u v) fun u : Λ => g u) •
      Measure.dirac (extend Λ σ),
    isProbabilityMeasure_boxSum β Λ g⟩

/-- The infinite-volume state in the external field `g`: the limit of the laws of free cubes. -/
noncomputable def fieldState (β : ℝ) (g : Site → ℝ) : ProbabilityMeasure (Site → Bool) :=
  limUnder atTop fun n => boxLaw β (cube n) g

/-- The infinite-volume state `P_h` at the critical coupling in the constant field `h`. -/
noncomputable def criticalState (h : ℝ) : ProbabilityMeasure (Site → Bool) :=
  fieldState criticalCoupling fun _ => h

/-- The covariance `K_h(x) = Cov_h(σ_0, σ_x)`. -/
noncomputable def stateCov (h : ℝ) (x : Site) : ℝ :=
  ProbabilityTheory.covariance (fun σ : Site → Bool => spin (σ 0)) (fun σ => spin (σ x))
    (criticalState h : Measure (Site → Bool))

/-- The point `j e₁`. -/
def axisPoint (j : ℕ) : Site := Pi.single 0 (j : ℤ)

/-- The lattice mass of (4.1), the inverse of the exponential correlation length along an axis:
the limit of `-j⁻¹ log K_h(j e₁)`. -/
noncomputable def latticeMass (h : ℝ) : ℝ :=
  limUnder atTop fun j : ℕ => -Real.log (stateCov h (axisPoint j)) / j

/-- The supremum of the rates `ν ≥ 0` for which there is a uniform bound `|K_h(x)| ≤ C exp (-ν |x|)`
with the Euclidean norm. -/
noncomputable def decayRate (h : ℝ) : ℝ :=
  sSup {ν : ℝ | 0 ≤ ν ∧ ∃ C : ℝ, ∀ x : Site, |stateCov h x| ≤ C * Real.exp (-ν * ‖scaled 1 x‖)}

/-- The average `A_r = r⁻³ ∑_{|x| ≤ r} G(x)` for real `r > 0`. -/
noncomputable def realAverage (corr : (k : ℕ) → (Fin k → Site) → ℝ) (r : ℝ) : ℝ :=
  (∑ x ∈ cube ⌊r⌋₊, corr 2 ![0, x]) / r ^ 3

/-! ### The exponents -/

/-- `y_h = 3 - Δ`. -/
noncomputable def yh (Δ : ℝ) : ℝ := 3 - Δ

/-- `p = Δ / y_h`. -/
noncomputable def pExp (Δ : ℝ) : ℝ := Δ / yh Δ

/-- `δ = 1 / p`. -/
noncomputable def deltaExp (Δ : ℝ) : ℝ := 1 / pExp Δ

/-- `α = (1 + p) / 2`. -/
noncomputable def alphaExp (Δ : ℝ) : ℝ := (1 + pExp Δ) / 2

/-- `b_R = R³ / s_R`. -/
noncomputable def bScale (s : ℝ → ℝ) (R : ℝ) : ℝ := R ^ 3 / s R

/-! ### Random distributions -/

/-- Real tempered distributions with the topology of pointwise convergence. -/
abbrev TemperedField := 𝓢(Space, ℝ) →Lₚₜ[ℝ] ℝ

noncomputable instance : MeasurableSpace TemperedField := borel _

instance : BorelSpace TemperedField := ⟨rfl⟩

noncomputable instance : Inhabited TemperedField := ⟨0⟩

/-- The decay that is used for test functions. -/
noncomputable def decay (x : Space) : ℝ := (1 + ‖x‖) ^ (-(4 : ℝ))

/-- The decay is positive. -/
theorem decay_pos (x : Space) : 0 < decay x := Real.rpow_pos_of_pos (by positivity) _

/-- The decay is summable over the lattice of mesh `1 / R`, for `R ≥ 1`. -/
theorem summable_decay {R : ℝ} (hR : 1 ≤ R) : Summable fun z : Site => decay (scaled R z) := by
  let L := Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
  have hmem (z : Site) : scaled 1 z ∈ L := by
    refine (Module.Basis.mem_span_iff_repr_mem ℤ _ _).mpr fun i => ⟨z i, by simp [scaled]⟩
  have hinj : Function.Injective fun z : Site => (⟨scaled 1 z, hmem z⟩ : L) := fun u v h => by
    funext i
    simpa [scaled] using congrArg (fun x : L => (x : Space) i) h
  have h := ZLattice.summable_norm_rpow L (-4) (by rw [ZLattice.rank ℝ L]; norm_num)
  refine ((h.comp_injective hinj).mul_left (R ^ 4)).of_norm_bounded_eventually ?_
  filter_upwards [(Set.finite_singleton (0 : Site)).compl_mem_cofinite] with z hz
  have hpos : 0 < ‖scaled 1 z‖ := norm_pos_iff.mpr fun h0 =>
    hz (hinj (Subtype.ext (h0.trans (by ext; simp [scaled]))))
  have hs : scaled R z = R⁻¹ • scaled 1 z := by ext; simp [scaled, div_eq_inv_mul]
  rw [Real.norm_of_nonneg (decay_pos _).le, decay, hs, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_left zero_le_one)
    (by norm_num)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) hpos.le, Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity), inv_inv]
  norm_cast

/-- A Schwartz function times a spin is bounded by a fixed seminorm times `decay`. -/
theorem norm_schwartz_mul_spin_le (f : 𝓢(Space, ℝ)) (x : Space) (b : Bool) :
    ‖f x * spin b‖ ≤ 2 ^ 4 * (Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℝ Space ℝ) f
      * decay x := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4, 0)) (k := 4) (n := 0)
    le_rfl le_rfl f x
  have hspin : ‖f x * spin b‖ = |f x| := by cases b <;> simp [spin]
  have hdecay : decay x = ((1 + ‖x‖) ^ 4)⁻¹ := by
    rw [decay, Real.rpow_neg (by positivity)]
    norm_cast
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  rwa [hspin, hdecay, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]

/-- The sum of a Schwartz function over the lattice of mesh `1 / R`, `R ≥ 1`, against spins
converges. -/
theorem summable_smear {R : ℝ} (hR : 1 ≤ R) (σ : Site → Bool) (f : 𝓢(Space, ℝ)) :
    Summable fun z : Site => f (scaled R z) * spin (σ z) :=
  .of_norm_bounded ((summable_decay hR).mul_left _) fun z => norm_schwartz_mul_spin_le f _ (σ z)

/-- The smeared sum is additive in the test function. -/
theorem smear_add {R : ℝ} (hR : 1 ≤ R) (s : ℝ) (σ : Site → Bool) (f g : 𝓢(Space, ℝ)) :
    s⁻¹ * ∑' z : Site, (f + g) (scaled R z) * spin (σ z)
      = s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z)
        + s⁻¹ * ∑' z : Site, g (scaled R z) * spin (σ z) := by
  rw [← mul_add, ← (summable_smear hR σ f).tsum_add (summable_smear hR σ g)]
  simp only [SchwartzMap.add_apply, add_mul]

/-- The smeared sum is homogeneous in the test function. -/
theorem smear_smul (s R : ℝ) (σ : Site → Bool) (a : ℝ) (f : 𝓢(Space, ℝ)) :
    s⁻¹ * ∑' z : Site, (a • f) (scaled R z) * spin (σ z)
      = (RingHom.id ℝ) a • (s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z)) := by
  simp only [SchwartzMap.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left, RingHom.id_apply]
  ring

/-- The smeared sum is bounded by a seminorm of the test function. -/
theorem smear_bound {R : ℝ} (hR : 1 ≤ R) (s : ℝ) (σ : Site → Bool) :
    ∃ (S : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ f : 𝓢(Space, ℝ),
      ‖s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z)‖
        ≤ C * S.sup (schwartzSeminormFamily ℝ Space ℝ) f := by
  refine ⟨Finset.Iic (4, 0), |s⁻¹| * (2 ^ 4 * ∑' z : Site, decay (scaled R z)),
    mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (tsum_nonneg fun z => (decay_pos _).le)),
    fun f => ?_⟩
  have h := tsum_of_norm_bounded ((summable_decay hR).mul_left _).hasSum fun z =>
    norm_schwartz_mul_spin_le f (scaled R z) (σ z)
  rw [tsum_mul_left] at h
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_right_comm _ _ _).le) (norm_nonneg _)

/-- The distribution `X_R` of a spin configuration: `X_R(f) = s⁻¹ ∑ f(z / R) σ_z` for `R ≥ 1`. -/
noncomputable def blockField (s R : ℝ) (σ : Site → Bool) : TemperedField :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) 𝓢(Space, ℝ) ℝ <|
    if hR : 1 ≤ R then
      SchwartzMap.mkCLMtoNormedSpace (fun f => s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z))
        (smear_add hR s σ) (smear_smul s R σ) (smear_bound hR s σ)
    else 0

/-- The law of `X_R`, for `R ≥ 1`, in the infinite-volume state of the critical model at the field
`t / s_R`. -/
noncomputable def magneticLaw (R t : ℝ) : ProbabilityMeasure TemperedField :=
  (criticalState (t / criticalScale R)).map (blockField (criticalScale R) R)

/-- The law of the continuum magnetic field `Φ_t`: the limit of the laws of `X_R` at the field
`t / s_R`. -/
noncomputable def magneticLimit (t : ℝ) : ProbabilityMeasure TemperedField :=
  limUnder atTop fun R : ℝ => magneticLaw R t

/-- The joint cumulant (connected correlation) of `X 0, …, X (k - 1)`, `k ≥ 1`: the sum over all
partitions of the index set into `m` blocks of `(-1)^(m-1) (m-1)!` times the product of the moments
of the blocks. -/
noncomputable def jointCumulant {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {k : ℕ}
    (X : Fin k → Ω → ℝ) : ℝ :=
  ∑ π : Finpartition (Finset.univ : Finset (Fin k)),
    (-1) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ) *
      ∏ B ∈ π.parts, ∫ ω, ∏ i ∈ B, X i ω ∂μ

/-! ### Rigid motions -/

/-- A rigid motion grows at most linearly, so it acts on Schwartz functions. -/
theorem motion_temperate (g : Space ≃ᵃⁱ[ℝ] Space) : Function.HasTemperateGrowth ⇑g := by
  have h : ⇑g = fun x => (g.linearIsometryEquiv.toContinuousLinearEquiv :
      Space →L[ℝ] Space) x + g 0 := by
    funext x
    have := g.map_vadd 0 x
    simpa using this
  rw [h]
  exact (ContinuousLinearMap.hasTemperateGrowth _).add (Function.HasTemperateGrowth.const _)

/-- The test function `f ∘ g` for a rigid motion `g`. -/
noncomputable def pullTest (g : Space ≃ᵃⁱ[ℝ] Space) : 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ) :=
  SchwartzMap.compCLMOfAntilipschitz ℝ (motion_temperate g) g.antilipschitzWith

/-- The distribution `f ↦ T (f ∘ g)` for a rigid motion `g`. -/
noncomputable def pullField (g : Space ≃ᵃⁱ[ℝ] Space) (T : TemperedField) : TemperedField :=
  PointwiseConvergenceCLM.precomp ℝ (pullTest g) T

/-- The reflection of the first coordinate, which plays the role of time. -/
noncomputable def timeReflection : Space ≃ᵃⁱ[ℝ] Space :=
  (LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 =>
    if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ).toAffineIsometryEquiv

/-- The motion `x ↦ x - u e₁`.  Composition with it moves the support of a test function by
`u e₁`. -/
noncomputable def timeShift (u : ℝ) : Space ≃ᵃⁱ[ℝ] Space :=
  AffineIsometryEquiv.constVAdd ℝ Space (-(EuclideanSpace.single 0 u))

/-! ### Reflection positivity, time evolution and gap -/

/-- A bounded continuous complex function of finitely many smears of the field with smooth compact
tests supported in the half space `x₁ > 0`. -/
def IsHalfSpaceCylinder (F : TemperedField → ℂ) : Prop :=
  ∃ (n : ℕ) (f : Fin n → 𝓢(Space, ℝ)) (φ : (Fin n → ℝ) → ℂ),
    (∀ i, HasCompactSupport (f i)) ∧ (∀ i, tsupport (f i) ⊆ {x | 0 < x 0}) ∧
      Continuous φ ∧ (∃ C, ∀ y, ‖φ y‖ ≤ C) ∧ F = fun T => φ fun i => T (f i)

/-- Sums of such functions are such functions. -/
theorem IsHalfSpaceCylinder.add {F G : TemperedField → ℂ} (hF : IsHalfSpaceCylinder F)
    (hG : IsHalfSpaceCylinder G) : IsHalfSpaceCylinder (F + G) := by
  obtain ⟨n, f, φ, hf, hf', hφ, ⟨C, hC⟩, rfl⟩ := hF
  obtain ⟨m, g, ψ, hg, hg', hψ, ⟨D, hD⟩, rfl⟩ := hG
  refine ⟨n + m, Fin.append f g, fun y => φ (fun i => y (Fin.castAdd m i))
    + ψ fun i => y (Fin.natAdd n i), fun i => ?_, fun i => ?_, by fun_prop,
    ⟨C + D, fun y => (norm_add_le _ _).trans (add_le_add (hC _) (hD _))⟩, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hf i
    · simpa using hg i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hf' i
    · simpa using hg' i
  · funext T
    simp

/-- The zero function is such a function. -/
theorem IsHalfSpaceCylinder.zero : IsHalfSpaceCylinder 0 :=
  ⟨0, Fin.elim0, 0, fun i => i.elim0, fun i => i.elim0, continuous_const, ⟨0, by simp⟩, rfl⟩

/-- Multiples of such functions are such functions. -/
theorem IsHalfSpaceCylinder.smul (c : ℂ) {F : TemperedField → ℂ} (hF : IsHalfSpaceCylinder F) :
    IsHalfSpaceCylinder (c • F) := by
  obtain ⟨n, f, φ, hf, hf', hφ, ⟨C, hC⟩, rfl⟩ := hF
  refine ⟨n, f, fun y => c * φ y, hf, hf', by fun_prop, ⟨‖c‖ * C, fun y => ?_⟩, rfl⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)

/-- The constant function one is such a function. -/
theorem IsHalfSpaceCylinder.one : IsHalfSpaceCylinder fun _ => 1 :=
  ⟨0, Fin.elim0, fun _ => 1, fun i => i.elim0, fun i => i.elim0, continuous_const,
    ⟨1, by simp⟩, rfl⟩

/-- The complex vector space of these functions. -/
def halfSpaceCylinders : Submodule ℂ (TemperedField → ℂ) where
  carrier := {F | IsHalfSpaceCylinder F}
  add_mem' hF hG := IsHalfSpaceCylinder.add hF hG
  zero_mem' := IsHalfSpaceCylinder.zero
  smul_mem' c _ hF := IsHalfSpaceCylinder.smul c hF

/-- The constant function one, which becomes the vacuum. -/
def oneCylinder : halfSpaceCylinders := ⟨fun _ => 1, IsHalfSpaceCylinder.one⟩

/-- The Hilbert space and the time evolution of a law `μ` on distributions.  Every `F` in
`halfSpaceCylinders` gives a vector `vec F`, the scalar product of `vec F` and `vec G` is the mean
of `(Θ F) G`, where `Θ F` is the complex conjugate of `F` with reflected tests, these vectors are
dense, and `T u` translates supports by `u e₁`.  The operators `T u` for `u ≥ 0` form a strongly
continuous semigroup of symmetric contractions.  If `H` is complete, as in `HasMassGap`, then
`T u = exp (-u A)` with a nonnegative self-adjoint generator `A`, which is not constructed here. -/
structure IsTimeEvolution (μ : Measure TemperedField) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (vec : halfSpaceCylinders →ₗ[ℂ] H) (T : ℝ → H →L[ℂ] H) : Prop where
  inner_vec : ∀ F G : halfSpaceCylinders,
    ⟪vec F, vec G⟫_ℂ = ∫ ω, conj (F.1 (pullField timeReflection ω)) * G.1 ω ∂μ
  dense : DenseRange vec
  shift : ∀ u, 0 ≤ u → ∀ F G : halfSpaceCylinders,
    (∀ ω, G.1 ω = F.1 (pullField (timeShift u) ω)) → T u (vec F) = vec G
  semigroup : ∀ u v, 0 ≤ u → 0 ≤ v → T (u + v) = T u ∘L T v
  symmetric : ∀ u, 0 ≤ u → ∀ v w, ⟪T u v, w⟫_ℂ = ⟪v, T u w⟫_ℂ
  contraction : ∀ u, 0 ≤ u → ‖T u‖ ≤ 1
  strongly_continuous : ∀ v, ContinuousOn (fun u => T u v) (Ici 0)

/-- The time evolution of the law `μ` has a simple vacuum and the gap `m`: the only invariant
vectors are the multiples of the vacuum `Ω = vec 1`, and on the orthogonal complement of `Ω` the
norm of `T u = exp (-u A)` is exactly `exp (-m u)`.  So `m` is the infimum of the spectrum of `A`
there, and for `m > 0` it is a gap in the proper sense. -/
def HasMassGap (μ : Measure TemperedField) (m : ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (vec : halfSpaceCylinders →ₗ[ℂ] H) (T : ℝ → H →L[ℂ] H),
    IsTimeEvolution μ vec T ∧
      (∀ v, (∀ u, 0 ≤ u → T u v = v) → ∃ c : ℂ, v = c • vec oneCylinder) ∧
      ∀ u, 0 ≤ u → IsLUB {r : ℝ | ∃ v, ⟪vec oneCylinder, v⟫_ℂ = 0 ∧ ‖v‖ ≤ 1 ∧ r = ‖T u v‖}
        (Real.exp (-(m * u)))

/-! ### Printed results on the critical model -/

/-- T. C. Huang, Hexagon 2612.02399v1, Theorem 1.1, the parts used here, for given correlations
`corr` and spin dimension `Δ`: all joint moments of `X_R` on Schwartz functions converge as
`R → ∞`, and the two-point function of the limit is `c |x - y|^(-2 Δ)` with `c > 0` and
`1 / 2 < Δ < 3 / 4`. -/
structure ZeroFieldMoments (corr : (k : ℕ) → (Fin k → Site) → ℝ) (Δ : ℝ) : Prop where
  lower : 1 / 2 < Δ
  upper : Δ < 3 / 4
  moments : ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
    ∃ L : ℝ, Tendsto (fun R => latticeMoment corr R fun i => ⇑(f i)) atTop (𝓝 L)
  pair : ∃ c : ℝ, 0 < c ∧ ∀ f g : 𝓢(Space, ℝ),
    Tendsto (fun R => latticeMoment corr R ![⇑f, ⇑g]) atTop
      (𝓝 (c * ∫ x : Space × Space, f x.1 * g x.2 * ‖x.1 - x.2‖ ^ (-(2 * Δ))))

/-- T. C. Huang, Hexagon 2612.02399v1, Theorem 14.4, the upper bound, for given correlations `corr`
and plus means `plus`: the mean of a central spin with plus boundary at distance `r ≥ 1` is at most
a constant times the square root of `A_r`. -/
def PlusBoundaryBound (corr : (k : ℕ) → (Fin k → Site) → ℝ) (plus : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r → plus r ≤ C * √(cubeAverage corr r)

/-- T. C. Huang, Hexagon 2612.02399v1, Theorem 1.1: besides the convergence of all moments and the
two-point function (`ZeroFieldMoments`), the limit has Euclidean symmetry, and its fourth cumulant
is strictly negative on four nonzero nonnegative smooth compactly supported tests.  At zero field
the moments of odd order vanish, so the fourth cumulant is the fourth moment minus the three
products of two-point functions. -/
structure ZeroFieldLimit (corr : (k : ℕ) → (Fin k → Site) → ℝ) (Δ : ℝ) : Prop
    extends ZeroFieldMoments corr Δ where
  euclidean : ∀ (g : Space ≃ᵃⁱ[ℝ] Space) (k : ℕ) (f f' : Fin k → 𝓢(Space, ℝ)),
    (∀ i x, f' i x = f i (g x)) → ∀ L : ℝ,
      Tendsto (fun R => latticeMoment corr R fun i => ⇑(f i)) atTop (𝓝 L) →
      Tendsto (fun R => latticeMoment corr R fun i => ⇑(f' i)) atTop (𝓝 L)
  fourth_cumulant : ∀ f : Fin 4 → 𝓢(Space, ℝ), (∀ i, HasCompactSupport (f i)) →
    (∀ i x, 0 ≤ f i x) → (∀ i, ∃ x, f i x ≠ 0) →
    ∃ L : ℝ, L < 0 ∧ Tendsto (fun R => latticeMoment corr R (fun i => ⇑(f i))
      - latticeMoment corr R ![⇑(f 0), ⇑(f 1)] * latticeMoment corr R ![⇑(f 2), ⇑(f 3)]
      - latticeMoment corr R ![⇑(f 0), ⇑(f 2)] * latticeMoment corr R ![⇑(f 1), ⇑(f 3)]
      - latticeMoment corr R ![⇑(f 0), ⇑(f 3)] * latticeMoment corr R ![⇑(f 1), ⇑(f 2)])
      atTop (𝓝 L)

/-- T. C. Huang, Hexagon 2612.02399v1, (4.20): `G(x)` is comparable to `A_r` at `|x| = r ≥ 1`,
in the maximum norm. -/
def PairAverageBound (corr : (k : ℕ) → (Fin k → Site) → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ (x : Site) (r : ℕ), 1 ≤ r → ‖x‖ = r →
    c * cubeAverage corr r ≤ corr 2 ![0, x] ∧ corr 2 ![0, x] ≤ C * cubeAverage corr r

/-- T. C. Huang, Hexagon 2612.02399v1, (7.12): for `1 ≤ r ≤ L` the ratio `A_r / A_L` lies between
constant multiples of `(L / r)^(1 + ε)` and `(L / r)^(3 / 2 - ξ)`, for some `ε, ξ > 0`. -/
def AverageRatioBound (corr : (k : ℕ) → (Fin k → Site) → ℝ) : Prop :=
  ∃ ε ξ c C : ℝ, 0 < ε ∧ 0 < ξ ∧ 0 < c ∧ ∀ r L : ℕ, 1 ≤ r → r ≤ L →
    c * ((L : ℝ) / r) ^ (1 + ε) ≤ cubeAverage corr r / cubeAverage corr L ∧
      cubeAverage corr r / cubeAverage corr L ≤ C * ((L : ℝ) / r) ^ (3 / 2 - ξ)

/-- The sites at maximum distance at most `r` from `z`. -/
def closedCube (z : Site) (r : ℕ) : Finset Site :=
  Fintype.piFinset fun i => Finset.Icc (z i - r) (z i + r)

/-- The probability that the spins in `S` have the values `τ`. -/
noncomputable def assignmentMass (μ : Measure (Site → Bool)) (S : Finset Site)
    (τ : Site → Bool) : ℝ :=
  μ.real {σ | ∀ x ∈ S, σ x = τ x}

/-- The logarithm of `p(b, e) / (p_B(b) p_D(e))` for the assignments `b`, `e` that `τ` gives on the
disjoint sets `B`, `D`. -/
noncomputable def logOdds (μ : Measure (Site → Bool)) (B D : Finset Site) (τ : Site → Bool) : ℝ :=
  Real.log (assignmentMass μ (B ∪ D) τ / (assignmentMass μ B τ * assignmentMass μ D τ))

/-- T. C. Huang, Hexagon 2612.02399v1, Corollary 14.7 with (14.19), for finite free subgraphs `Λ` of
the lattice with an arbitrary real field `g`, and averages `avg r` for `A_r`:

* `B` in a cube of radius `u` about `x`, `D` at distance at least `L > K u` from `x`, with the bound
  `C √(A_L / A_u)`,
* `B` and `D` in cubes of radii `u`, `v` whose centres have distance `L > K u, K v`, with the bound
  `C A_L / √(A_u A_v)`,
* `B` of diameter at most `C₁ L` at distance at least `c₁ L` from `D`, with the bound `C`.

A pinned site is covered as well: it is a site outside `Λ` whose spin acts on its neighbours through
the field `g`. -/
structure ConditionalOdds (β : ℝ) (avg : ℕ → ℝ) : Prop where
  exterior : ∃ K C : ℝ, ∀ (Λ B D : Finset Site) (g : Site → ℝ) (τ : Site → Bool),
    B ⊆ Λ → D ⊆ Λ → Disjoint B D → ∀ (x : Site) (u L : ℕ), 1 ≤ u → K * u < L →
    (∀ b ∈ B, dist b x ≤ u) → (∀ d ∈ D, (L : ℝ) ≤ dist d x) →
      |logOdds (boxLaw β Λ g) B D τ| ≤ C * √(avg L / avg u)
  two_cubes : ∃ K C : ℝ, ∀ (Λ B D : Finset Site) (g : Site → ℝ) (τ : Site → Bool),
    B ⊆ Λ → D ⊆ Λ → Disjoint B D → ∀ (x y : Site) (u v L : ℕ), 1 ≤ u → 1 ≤ v →
    K * u < L → K * v < L → dist x y = L →
    (∀ b ∈ B, dist b x ≤ u) → (∀ d ∈ D, dist d y ≤ v) →
      |logOdds (boxLaw β Λ g) B D τ| ≤ C * avg L / √(avg u * avg v)
  bounded_ratio : ∀ c₁ C₁ : ℝ, 0 < c₁ → 0 < C₁ → ∃ C : ℝ,
    ∀ (Λ B D : Finset Site) (g : Site → ℝ) (τ : Site → Bool),
    B ⊆ Λ → D ⊆ Λ → Disjoint B D → ∀ L : ℕ, 1 ≤ L →
    (∀ b ∈ B, ∀ b' ∈ B, dist b b' ≤ C₁ * L) → (∀ b ∈ B, ∀ d ∈ D, c₁ * L ≤ dist b d) →
      |logOdds (boxLaw β Λ g) B D τ| ≤ C

/-- The difference `D(F, B) = E[F | B+] - E[F | B-]` of the means of `F` given that all spins of `B`
are plus and that all are minus.  For an increasing function `F` in the ferromagnetic model it is
the range of the conditional mean of `F` over the assignments of `B`. -/
noncomputable def pinnedRange (μ : Measure (Site → Bool)) (F : (Site → Bool) → ℝ)
    (B : Finset Site) : ℝ :=
  (∫ σ in {σ | ∀ x ∈ B, σ x = true}, F σ ∂μ) / μ.real {σ | ∀ x ∈ B, σ x = true}
    - (∫ σ in {σ | ∀ x ∈ B, σ x = false}, F σ ∂μ) / μ.real {σ | ∀ x ∈ B, σ x = false}

/-- The normalized block spin `Z_B = (|B| √a)⁻¹ ∑_{x ∈ B} σ_x`. -/
noncomputable def blockSpin (B : Finset Site) (a : ℝ) (σ : Site → Bool) : ℝ :=
  (∑ x ∈ B, spin (σ x)) / (B.card * √a)

/-- T. C. Huang, Hexagon 2612.02399v1, (15.9), with averages `avg r` for `A_r`: there is an integer
`H` such that for every `δ > 0` there is a finite `M` with
`D_g(F, B) ≤ δ D_g(F, H B) + M Cov_g(F, Z_B)` for all cubes `B` of radius `d ≥ 1`, all fields `g` of
finite support that vanish on the cube `H B`, and all increasing functions `F` of finitely many
spins outside `H B`. -/
def OscillationBound (β : ℝ) (avg : ℕ → ℝ) : Prop :=
  ∃ H : ℕ, 2 ≤ H ∧ ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ (z : Site) (d : ℕ), 1 ≤ d →
    ∀ g : Site → ℝ, g.support.Finite → (∀ x ∈ closedCube z (H * d), g x = 0) →
    ∀ F : (Site → Bool) → ℝ, Monotone F →
      (∃ T : Finset Site, DependsOn F T ∧ Disjoint T (closedCube z (H * d))) →
      pinnedRange (fieldState β g) F (closedCube z d)
        ≤ δ * pinnedRange (fieldState β g) F (closedCube z (H * d))
          + M * ProbabilityTheory.covariance F (blockSpin (closedCube z d) (avg d))
              (fieldState β g : Measure (Site → Bool))

/-! ### Lengths and amplitudes -/

/-- The magnetization `m(h) = E_h σ_0` of the critical model. -/
noncomputable def stateMagnetization (h : ℝ) : ℝ :=
  ∫ σ : Site → Bool, spin (σ 0) ∂(criticalState h : Measure (Site → Bool))

/-- The exponential correlation length along an axis. -/
noncomputable def expLength (h : ℝ) : ℝ := 1 / latticeMass h

/-- The second moment correlation length. -/
noncomputable def secondMomentLength (h : ℝ) : ℝ :=
  √((∑' x : Site, ‖scaled 1 x‖ ^ 2 * stateCov h x) / (6 * ∑' x : Site, stateCov h x))

/-- `Γ` is a finite measure on `ℝ³`, and the covariance of the field at the tests `f` and `g` is the
integral of `f(u) g(u + v)` over `du dΓ(v)`. -/
structure IsCovarianceMeasure (μ : Measure TemperedField) (Γ : Measure Space) : Prop where
  finite : IsFiniteMeasure Γ
  covariance : ∀ f g : 𝓢(Space, ℝ),
    ProbabilityTheory.covariance (fun ω : TemperedField => ω f) (fun ω => ω g) μ
      = ∫ v : Space, (∫ u : Space, f u * g (u + v)) ∂Γ

/-! ### Point correlations -/

/-- The site `⌊R x⌋`, with the integer part taken in every coordinate. -/
noncomputable def latticePoint (R : ℝ) (x : Space) : Site := fun i => ⌊R * x i⌋

/-- The function `U_{R,n}` of Section 8: `b_R ^ n` times the joint cumulant of the spins at the sites
`⌊R x 0⌋, …, ⌊R x (n - 1)⌋` in the infinite-volume state of the critical model at the field
`t / s_R`. -/
noncomputable def pointCumulant (R t : ℝ) {n : ℕ} (x : Fin n → Space) : ℝ :=
  bScale criticalScale R ^ n *
    jointCumulant (criticalState (t / criticalScale R) : Measure (Site → Bool))
      fun (i : Fin n) (σ : Site → Bool) => spin (σ (latticePoint R (x i)))

end IsingMag

section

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
  sorry

end IsingMag

end

section

open Filter Topology MeasureTheory Set

namespace IsingMag

/-- **Theorem 1.2 (Magnetic length and mixing).**  Given the printed results in the hypotheses, let
`h = t / s_R` with `|t|` in the compact interval `[t₀, t₁]` of `(0, ∞)`.  There are constants that
depend only on this interval with:

* (1.2): for `R ≥ 1`, a nonempty set `V` in the cube of radius `a`, `1 ≤ a ≤ R`, about `x`, a set
  `U` at distance at least `r ≥ C R` from `x`, and events `E` on `V` and `F` on `U` of positive
  probability, `|log (P_h(E ∩ F) / (P_h(E) P_h(F)))| ≤ C √(A_R / A_a) q_U exp (-c r / R)`, where
  `q_U = √(A_R / A_b)` if `U` lies in a cube of radius `b`, `1 ≤ b ≤ R`, and `q_U = 1` otherwise;
* (1.3): `c A_{n ∧ R} exp (-C n / R) ≤ K_h(x) ≤ C A_{n ∧ R} exp (-c n / R)` for all `x`, where
  `n = 1 ∨ |x|` with the maximum norm, and all sufficiently large `R`;
* the limit that defines the inverse correlation length along an axis exists and has order `1 / R`,
  for all sufficiently large `R`.

The correlation length is `|h| ^ (-1 / y_h + o(1))` as `h → 0`.  At each fixed `t ≠ 0` the inverse
length multiplied by `R` converges to the gap `m(t) = |t| ^ (1 / y_h) m₁` of Theorem 1.1, and so
does `R` times the best uniform rate of exponential decay in the Euclidean norm. -/
theorem magnetic_length (Δ : ℝ)
    (hlimit : ZeroFieldLimit criticalCorr Δ)
    (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hpair : PairAverageBound criticalCorr) (hratio : AverageRatioBound criticalCorr)
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hosc : OscillationBound criticalCoupling (cubeAverage criticalCorr)) :
    (∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ ≤ t₁ → ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧
      -- (1.2)
      (∀ t R : ℝ, t₀ ≤ |t| → |t| ≤ t₁ → 1 ≤ R →
        ∀ (x : Site) (a r : ℝ) (V U : Set Site) (E F : Set (Site → Bool)),
        1 ≤ a → a ≤ R → V.Nonempty → (∀ v ∈ V, dist v x ≤ a) →
        C * R ≤ r → (∀ u ∈ U, r ≤ dist u x) →
        MeasurableSet[cylinderEvents V] E → MeasurableSet[cylinderEvents U] F →
        0 < (criticalState (t / criticalScale R) : Measure (Site → Bool)).real E →
        0 < (criticalState (t / criticalScale R) : Measure (Site → Bool)).real F →
        0 < (criticalState (t / criticalScale R) : Measure (Site → Bool)).real (E ∩ F) ∧
        |Real.log ((criticalState (t / criticalScale R) : Measure (Site → Bool)).real (E ∩ F)
            / ((criticalState (t / criticalScale R) : Measure (Site → Bool)).real E
              * (criticalState (t / criticalScale R) : Measure (Site → Bool)).real F))|
          ≤ C * √(realAverage criticalCorr R / realAverage criticalCorr a)
            * Real.exp (-(c * r / R)) ∧
        ∀ (z : Site) (b : ℝ), 1 ≤ b → b ≤ R → (∀ u ∈ U, dist u z ≤ b) →
          |Real.log ((criticalState (t / criticalScale R) : Measure (Site → Bool)).real (E ∩ F)
              / ((criticalState (t / criticalScale R) : Measure (Site → Bool)).real E
                * (criticalState (t / criticalScale R) : Measure (Site → Bool)).real F))|
            ≤ C * √(realAverage criticalCorr R / realAverage criticalCorr a)
              * √(realAverage criticalCorr R / realAverage criticalCorr b)
              * Real.exp (-(c * r / R))) ∧
      -- (1.3)
      (∀ t R : ℝ, t₀ ≤ |t| → |t| ≤ t₁ → R₀ ≤ R → ∀ x : Site,
        c * realAverage criticalCorr (min (max 1 ‖x‖) R) * Real.exp (-(C * max 1 ‖x‖ / R))
            ≤ stateCov (t / criticalScale R) x ∧
          stateCov (t / criticalScale R) x
            ≤ C * realAverage criticalCorr (min (max 1 ‖x‖) R)
              * Real.exp (-(c * max 1 ‖x‖ / R))) ∧
      -- the inverse correlation length along an axis
      ∀ t R : ℝ, t₀ ≤ |t| → |t| ≤ t₁ → R₀ ≤ R →
        Tendsto (fun j : ℕ => -Real.log (stateCov (t / criticalScale R) (axisPoint j)) / j) atTop
          (𝓝 (latticeMass (t / criticalScale R))) ∧
        c / R ≤ latticeMass (t / criticalScale R) ∧ latticeMass (t / criticalScale R) ≤ C / R) ∧
    -- the exponent of the correlation length
    Tendsto (fun h : ℝ => Real.log (1 / latticeMass h) / Real.log |h|) (𝓝[≠] 0)
      (𝓝 (-(1 / yh Δ))) ∧
    -- the inverse length and the best decay rate converge to the gap
    ∃ m₁ : ℝ, 0 < m₁ ∧ ∀ t : ℝ, t ≠ 0 →
      HasMassGap (magneticLimit t) (|t| ^ (1 / yh Δ) * m₁) ∧
      Tendsto (fun R : ℝ => R * latticeMass (t / criticalScale R)) atTop
        (𝓝 (|t| ^ (1 / yh Δ) * m₁)) ∧
      Tendsto (fun R : ℝ => R * decayRate (t / criticalScale R)) atTop
        (𝓝 (|t| ^ (1 / yh Δ) * m₁)) := by
  sorry

end IsingMag

end

section

open Filter Topology MeasureTheory Set

namespace IsingMag

/-- **Theorem 1.3 (Equation of state).**  Given the two printed results in the hypotheses, let
`P(h)` be the infinite-volume log partition function per site and `m(h)` the mean of a spin in
infinite volume, for the nearest-neighbour Ising model on `ℤ³` at the critical coupling with
constant field `h`.  Let `Δ` be the spin dimension of the zero-field limit, `p = Δ / (3 - Δ)`,
`α = (1 + p) / 2`, `b_R = R³ / s_R`.  Then there is `M > 0` with

* `b_R m(t / s_R) → M t ^ p` and `R³ (P(t / s_R) - P(0)) → M t ^ (1 + p) / (1 + p)`, locally
  uniformly for `t > 0` with all derivatives,
* `m` varies regularly at `0+` with exponent `p = 1 / δ`,
* the zeros `w = exp (-2 i θ)` of the box partition functions lie on the unit circle, their
  averages in the variable `sin² θ` converge weakly to a probability measure `μ` on `[0, 1]`, and
  `R³ μ([0, u / s_R²]) → M sin(π α) / (π α) u ^ α` for every `u > 0`.

The limits `P` and `m` exist for every real `h`, and `m` is the same for all boundary values in
`[-1, 1]`. -/
theorem equation_of_state (Δ : ℝ)
    (hmoments : ZeroFieldMoments criticalCorr Δ)
    (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling)) :
    ∃ (P m : ℝ → ℝ) (μ : Measure ℝ) (M : ℝ), 0 < M ∧
      -- the thermodynamic limits
      (∀ h, Tendsto (fun n => pressureBox criticalCoupling n h) atTop (𝓝 (P h))) ∧
      (∀ h, ∀ τ : ℕ → Site → ℝ, (∀ n x, |τ n x| ≤ 1) →
        Tendsto (fun n => boxMean criticalCoupling (cube n)
          (fun x => h + boundaryField criticalCoupling (cube n) (τ n) x) 0) atTop (𝓝 (m h))) ∧
      (∀ h, HasDerivAt P (m h) h) ∧
      -- (1.4) with all derivatives
      (∀ j : ℕ,
        TendstoLocallyUniformlyOn
          (fun R => iteratedDeriv j fun t => bScale criticalScale R * m (t / criticalScale R))
          (iteratedDeriv j fun t => M * t ^ pExp Δ) atTop (Ioi 0) ∧
        TendstoLocallyUniformlyOn
          (fun R => iteratedDeriv j fun t => R ^ 3 * (P (t / criticalScale R) - P 0))
          (iteratedDeriv j fun t => M / (1 + pExp Δ) * t ^ (1 + pExp Δ)) atTop (Ioi 0)) ∧
      -- regular variation
      (∀ t, 0 < t → Tendsto (fun h => m (t * h) / m h) (𝓝[>] 0) (𝓝 (t ^ pExp Δ))) ∧
      -- the zeros of the finite partition functions
      (∀ n h, ((partitionFn (fun u v : cube n => coupling criticalCoupling u v) fun _ => h : ℝ) : ℂ)
        = Real.exp ((cube n).card * h)
          * (zeroPolynomial criticalCoupling (cube n)).eval (Real.exp (-2 * h) : ℂ)) ∧
      (∀ n, (zeroPolynomial criticalCoupling (cube n)).roots.card = (cube n).card) ∧
      (∀ n, ∀ w ∈ (zeroPolynomial criticalCoupling (cube n)).roots, ‖w‖ = 1) ∧
      -- the thermodynamic measure of the zeros and its scaling
      IsProbabilityMeasure μ ∧ μ (Icc 0 1)ᶜ = 0 ∧
      (∀ F : ℝ → ℝ, Continuous F →
        Tendsto (fun n => zeroAverage criticalCoupling (cube n) F) atTop (𝓝 (∫ x, F x ∂μ))) ∧
      ∀ u : ℝ, 0 < u →
        Tendsto (fun R => R ^ 3 * μ.real (Icc 0 (u / criticalScale R ^ 2))) atTop
          (𝓝 (M * Real.sin (Real.pi * alphaExp Δ) / (Real.pi * alphaExp Δ) * u ^ alphaExp Δ)) := by
  sorry

end IsingMag

end

section

open Filter Topology MeasureTheory Set

namespace IsingMag

/-- **Proposition 6.1.**  Given the printed results in the hypotheses, let `t ≠ 0`, `h = t / s_R`,
and let `m(t) = |t| ^ (1 / y_h) m₁` be the gap of the continuum field `Φ_t`.

* `R` times the inverse correlation length along an axis converges to `m(t)`;
* (6.1): for every `0 < ν < m(t)` there is a constant `C` with
  `K_h(x) ≤ C A_R exp (-ν |x| / R)` for all `x` of Euclidean norm at least `R`, for all large `R`;
* `R` times the supremum of the rates of exponential decay that hold in every direction converges to
  the same limit. -/
theorem mass_convergence (Δ : ℝ)
    (hlimit : ZeroFieldLimit criticalCorr Δ)
    (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hpair : PairAverageBound criticalCorr) (hratio : AverageRatioBound criticalCorr)
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hosc : OscillationBound criticalCoupling (cubeAverage criticalCorr)) :
    ∃ m₁ : ℝ, 0 < m₁ ∧ ∀ t : ℝ, t ≠ 0 →
      HasMassGap (magneticLimit t) (|t| ^ (1 / yh Δ) * m₁) ∧
      Tendsto (fun R : ℝ => R * latticeMass (t / criticalScale R)) atTop
        (𝓝 (|t| ^ (1 / yh Δ) * m₁)) ∧
      (∀ ν : ℝ, 0 < ν → ν < |t| ^ (1 / yh Δ) * m₁ → ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ x : Site,
        R ≤ ‖scaled 1 x‖ → stateCov (t / criticalScale R) x
          ≤ C * realAverage criticalCorr R * Real.exp (-(ν * ‖scaled 1 x‖ / R))) ∧
      Tendsto (fun R : ℝ => R * decayRate (t / criticalScale R)) atTop
        (𝓝 (|t| ^ (1 / yh Δ) * m₁)) := by
  sorry

end IsingMag

end

section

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
  sorry

end IsingMag

end

section

open Filter Topology MeasureTheory Set

namespace IsingMag

/-- **Corollary 8.2.**  Given the printed results in the hypotheses, the limit of `ξ₂(h) / ξ_exp(h)`
as `h ↓ 0`, which exists by Corollary 7.1, lies strictly between zero and one. -/
theorem length_ratio_lt_one (Δ : ℝ)
    (hlimit : ZeroFieldLimit criticalCorr Δ)
    (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hpair : PairAverageBound criticalCorr) (hratio : AverageRatioBound criticalCorr)
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hosc : OscillationBound criticalCoupling (cubeAverage criticalCorr)) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      Tendsto (fun h : ℝ => secondMomentLength h / expLength h) (𝓝[>] 0) (𝓝 q) := by
  sorry

end IsingMag

end

section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingMag

/-- **Proposition 8.1 (Point correlations and sum rules).**  Given the printed results in the
hypotheses, let `t > 0`, and let `n = k + 1 ≥ 2` be
the number of points.  There is a function `U` of `n` points of `ℝ³` such that

* `U` is continuous on tuples of distinct points, and `U_{R,n} → U` locally uniformly there;
* `U` is the density of the connected `n`-point function of `Φ_t`: for all Schwartz tests `f i` the
  product `∏ f_i(x_i) U(x)` is integrable, and its integral is the joint cumulant of the `Φ_t(f_i)`,
  so nothing is supported on coincidences;
* for some `c > 0` that may depend on `n` and `t`, with the first point at the origin, `U` is
  integrable in the other points with the weight `exp (c max |x_i|)`, and `U_{R,n} → U` in `L¹` with
  this weight;
* the integral of `U(0, x_2, …, x_n)` is the derivative of order `n - 1` of `M t ^ p` at `t`.

Here `M > 0` is the amplitude of Theorem 1.3: `b_R m(t / s_R) → M t ^ p` for all `t > 0`.  The
states and the law of `Φ_t` exist by Theorem 1.1, `magnetic_field`, under the same hypotheses. -/
theorem point_limits (Δ : ℝ)
    (hlimit : ZeroFieldLimit criticalCorr Δ)
    (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hpair : PairAverageBound criticalCorr) (hratio : AverageRatioBound criticalCorr)
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hosc : OscillationBound criticalCoupling (cubeAverage criticalCorr)) :
    ∃ M : ℝ, 0 < M ∧
      (∀ t : ℝ, 0 < t →
        Tendsto (fun R => bScale criticalScale R * stateMagnetization (t / criticalScale R)) atTop
          (𝓝 (M * t ^ pExp Δ))) ∧
      ∀ t : ℝ, 0 < t → ∀ k : ℕ, 1 ≤ k → ∃ U : (Fin (k + 1) → Space) → ℝ,
        -- limits at distinct points
        ContinuousOn U {x | Function.Injective x} ∧
        TendstoLocallyUniformlyOn (fun (R : ℝ) (x : Fin (k + 1) → Space) => pointCumulant R t x) U
          atTop {x | Function.Injective x} ∧
        -- the density of the connected function
        (∀ f : Fin (k + 1) → 𝓢(Space, ℝ),
          Integrable (fun x : Fin (k + 1) → Space => (∏ i, f i (x i)) * U x) ∧
          ∫ x : Fin (k + 1) → Space, (∏ i, f i (x i)) * U x
            = jointCumulant (magneticLimit t : Measure TemperedField)
                fun (i : Fin (k + 1)) (ω : TemperedField) => ω (f i)) ∧
        -- convergence in `L¹` with an exponential weight, the first point at the origin
        (∃ c : ℝ, 0 < c ∧
          Integrable (fun y : Fin k → Space =>
            U (Fin.cons (0 : Space) y : Fin (k + 1) → Space) * Real.exp (c * ‖y‖)) ∧
          Tendsto (fun R : ℝ => ∫⁻ y : Fin k → Space, ENNReal.ofReal
            (|pointCumulant R t (Fin.cons (0 : Space) y : Fin (k + 1) → Space)
                - U (Fin.cons (0 : Space) y : Fin (k + 1) → Space)| * Real.exp (c * ‖y‖)))
            atTop (𝓝 0)) ∧
        -- the sum rule
        ∫ y : Fin k → Space, U (Fin.cons (0 : Space) y : Fin (k + 1) → Space)
          = iteratedDeriv k (fun s : ℝ => M * s ^ pExp Δ) t := by
  sorry

end IsingMag

end

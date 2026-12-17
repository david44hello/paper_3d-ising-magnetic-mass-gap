-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Defs.Exponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import IsingMag.Proofs.Integrals
public import IsingMag.Proofs.Algebra
public import IsingMag.Proofs.Finite
public import IsingMag.Proofs.Magnetic
public import IsingMag.Proofs.Sequences
public import IsingMag.Proofs.Response
public import IsingMag.Proofs.LeeYang

/-!
# The paper's claims

One theorem per formalized claim of the paper, named by the paper's numbering.

The paper constructs the scaling limit of the critical three-dimensional Ising model in a magnetic
field. Its probabilistic and field-theoretic constructions (infinite-volume Ising Gibbs states,
their scaling limits as random tempered distributions, the Osterwalder–Schrader time evolution and
its spectral gap, the mixing estimates of Section 3, the mass transfer of Section 6 and the point
limits of Section 8) are not formalized here: there are no Ising Gibbs states and no
Osterwalder–Schrader reconstruction in Lean's library. The rows below are the paper's own
deductive steps, each proved for every input satisfying the stated hypotheses. An input that the
paper takes from its references, or derives from the unformalized constructions, is an explicit
hypothesis of the row that uses it.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace IsingMag

/-! ## Section 1: the exponents -/

/-- Section 1, Theorems 1.1–1.3: for `1/2 < Δ < 3/4` the exponents satisfy
`9/4 < y_h < 5/2`, `1/5 < p < 1/3`, `δ = 1/p = (3 - Δ)/Δ` with `3 < δ < 5`, and `3/5 < α < 2/3`;
in particular the magnetic correlation-length exponent is `1/y_h = 1/(3 - Δ)` and the critical
isotherm exponent is `δ = (3 - Δ)/Δ`. -/
theorem sec1_exponents (Δ : ℝ) (h1 : 1 / 2 < Δ) (h2 : Δ < 3 / 4) :
    9 / 4 < yh Δ ∧ yh Δ < 5 / 2 ∧ 1 / 5 < pExp Δ ∧ pExp Δ < 1 / 3 ∧
      deltaExp Δ = (3 - Δ) / Δ ∧ 3 < deltaExp Δ ∧ deltaExp Δ < 5 ∧
      3 / 5 < alphaExp Δ ∧ alphaExp Δ < 2 / 3 :=
  sec1_exponents_proof Δ h1 h2

/-! ## Section 2: the magnetic scale -/

/-- Equation (2.1), second limit: if `s_{aR}/s_R → a^{y_h}` then `b_{aR}/b_R → a^Δ`. -/
theorem eq_2_1_b_ratio (Δ : ℝ) (s : ℝ → ℝ) (hs : ∀ R, 1 ≤ R → 0 < s R) (a : ℝ) (ha : 0 < a)
    (hrv : Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ yh Δ))) :
    Tendsto (fun R => bScale s (a * R) / bScale s R) atTop (𝓝 (a ^ Δ)) :=
  eq_2_1_b_ratio_proof Δ s hs a ha hrv

/-- Equation (2.2), consequences: from `c (L/r)^{1+ε} ≤ A_r/A_L` and `χ_r = r³ A_r` follows
`χ_L/χ_r ≤ C (L/r)^{2-ε}` for `1 ≤ r ≤ L`; and from `s_r ≍ r³ √A_r` follows `b_r^{-2} ≍ A_r`. -/
theorem eq_2_2_consequences (A χ s : ℝ → ℝ) (hA : ∀ r, 1 ≤ r → 0 < A r)
    (hχ : ∀ r, 1 ≤ r → χ r = r ^ 3 * A r) (c ε : ℝ) (hc : 0 < c)
    (hlow : ∀ r L, 1 ≤ r → r ≤ L → c * (L / r) ^ (1 + ε) ≤ A r / A L)
    (c₁ C₁ : ℝ) (hc₁ : 0 < c₁)
    (hs : ∀ r, 1 ≤ r → c₁ * (r ^ 3 * Real.sqrt (A r)) ≤ s r ∧ s r ≤ C₁ * (r ^ 3 * Real.sqrt (A r))) :
    (∃ C : ℝ, ∀ r L, 1 ≤ r → r ≤ L → χ L / χ r ≤ C * (L / r) ^ (2 - ε)) ∧
      ∀ r, 1 ≤ r → c₁ ^ 2 * A r ≤ (bScale s r)⁻¹ ^ 2 ∧ (bScale s r)⁻¹ ^ 2 ≤ C₁ ^ 2 * A r :=
  eq_2_2_consequences_proof A χ s hA hχ c ε hc hlow c₁ C₁ hc₁ hs

/-! ## Section 3: the exponent bookkeeping of Lemma 3.2 and the cross ratios -/

/-- Lemma 3.2 (proof): for `0 < ε < 1` there are `γ > 0` and an integer `J > 4` with
`ε/2 > γ(1 - ε)` and `γJ > 2(1 + γ)`; then both costs `K^{-ε/2+γ(1-ε)}` and `K^{2(1+γ)-γJ}`
tend to zero as `K → ∞`. -/
theorem lemma_3_2_exponents (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ J : ℕ, 4 < J ∧ γ * (1 - ε) < ε / 2 ∧ 2 * (1 + γ) < γ * J ∧
      Tendsto (fun K : ℝ => K ^ (-ε / 2 + γ * (1 - ε)) + K ^ (2 * (1 + γ) - γ * J)) atTop
        (𝓝 0) :=
  lemma_3_2_exponents_proof ε hε0 hε1

/-- Lemma 3.2 (proof), the first cost: if `χ_u/χ_v ≤ C (u/v)^{2-ε}` for `1 ≤ v ≤ u`, then with
`L = ⌈KR⌉` and `d = ⌊R K^{-γ}⌋` (when `R K^{-γ} ≥ 2`),
`(d/L) (χ_R/χ_d) √(χ_L/χ_R) ≤ C' K^{-ε/2+γ(1-ε)}` with `C'` independent of `R` and `K`. -/
theorem lemma_3_2_first_cost (χ : ℝ → ℝ) (hχ : ∀ u, 1 ≤ u → 0 < χ u) (C ε γ : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ : 0 < γ)
    (hgrowth : ∀ u v, 1 ≤ v → v ≤ u → χ u / χ v ≤ C * (u / v) ^ (2 - ε)) :
    ∃ C' : ℝ, ∀ R K : ℝ, 1 ≤ R → 1 ≤ K → 2 ≤ R * K ^ (-γ) →
      (⌊R * K ^ (-γ)⌋₊ : ℝ) / (⌈K * R⌉₊ : ℝ) * (χ R / χ ⌊R * K ^ (-γ)⌋₊) *
          Real.sqrt (χ ⌈K * R⌉₊ / χ R) ≤
        C' * K ^ (-ε / 2 + γ * (1 - ε)) :=
  lemma_3_2_first_cost_proof χ hχ C ε γ hε0 hε1 hγ hgrowth

/-- Section 3.3, the cross ratios: let `p > 0` on a product of finite bounded lattices satisfy
the FKG lattice condition `p x p y ≤ p (x ⊔ y) p (x ⊓ y)`, and put
`B_* = log (p(⊤,⊤) p(⊥,⊥) / (p(⊤,⊥) p(⊥,⊤)))`. Then every absolute log cross ratio is at most
`2 B_*`, and so is the absolute log of `p(i,j) Z / (p_V(i) p_U(j))`, where `Z` is the total mass
and `p_V`, `p_U` are the marginal masses. -/
theorem sec3_3_cross_ratio {α β : Type*} [Fintype α] [Fintype β] [Lattice α] [BoundedOrder α]
    [Lattice β] [BoundedOrder β] (p : α × β → ℝ) (hp : ∀ x, 0 < p x)
    (hfkg : ∀ x y, p x * p y ≤ p (x ⊔ y) * p (x ⊓ y)) :
    let B := Real.log (p (⊤, ⊤) * p (⊥, ⊥) / (p (⊤, ⊥) * p (⊥, ⊤)))
    (∀ i i' : α, ∀ j j' : β,
        |Real.log (p (i, j) * p (i', j') / (p (i, j') * p (i', j)))| ≤ 2 * B) ∧
      ∀ (i : α) (j : β),
        |Real.log (p (i, j) * (∑ x, p x) / ((∑ j', p (i, j')) * (∑ i', p (i', j))))| ≤ 2 * B :=
  sec3_3_cross_ratio_proof p hp hfkg

/-! ## Section 4: log convexity on an axis -/

/-- Section 4: a positive log-convex sequence `k_j` satisfies
`k_j ≥ k_{2l} (k_{2l}/k_l)^{(j-2l)/l}` for `j ≥ 2l`, `l ≥ 1`. -/
theorem sec4_logconvex_lower (k : ℕ → ℝ) (hk : ∀ j, 0 < k j)
    (hlc : ∀ j, 1 ≤ j → k j ^ 2 ≤ k (j - 1) * k (j + 1)) (l j : ℕ) (hl : 1 ≤ l) (hj : 2 * l ≤ j) :
    k (2 * l) * (k (2 * l) / k l) ^ (((j : ℝ) - 2 * l) / l) ≤ k j :=
  sec4_logconvex_lower_proof k hk hlc l j hl hj

/-- Equation (4.1): for a positive log-convex sequence with
`a₁ e^{-Cj/R} ≤ k_j ≤ a₂ e^{-cj/R}`, the lattice mass `lim_j -j^{-1} log k_j` exists and lies in
`[c/R, C/R]`. -/
theorem eq_4_1_lattice_mass (k : ℕ → ℝ) (hk : ∀ j, 0 < k j)
    (hlc : ∀ j, 1 ≤ j → k j ^ 2 ≤ k (j - 1) * k (j + 1)) (R c C a₁ a₂ : ℝ) (hR : 0 < R)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hbounds : ∀ j : ℕ, a₁ * Real.exp (-C * j / R) ≤ k j ∧ k j ≤ a₂ * Real.exp (-c * j / R)) :
    ∃ μ : ℝ, Tendsto (fun j : ℕ => -Real.log (k j) / j) atTop (𝓝 μ) ∧ c / R ≤ μ ∧ μ ≤ C / R :=
  eq_4_1_lattice_mass_proof k hk hlc R c C a₁ a₂ hR ha₁ ha₂ hbounds

/-! ## Section 5: reflection and the gap -/

/-- Section 5.4 (and Section 6.1): if a bilinear form `B` (the covariance) is nonnegative on
pairs of increasing functions (association), and `D⁺ ± D`, `E⁺ ± E` are increasing, then
`|B(D, E)| ≤ B(D⁺, E⁺)`. -/
theorem sec5_4_cov_domination {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (Inc : Set E) (hassoc : ∀ f ∈ Inc, ∀ g ∈ Inc, 0 ≤ B f g)
    (D Dp F Fp : E) (hD₁ : Dp + D ∈ Inc) (hD₂ : Dp - D ∈ Inc) (hF₁ : Fp + F ∈ Inc)
    (hF₂ : Fp - F ∈ Inc) :
    |B D F| ≤ B Dp Fp :=
  sec5_4_cov_domination_proof B Inc hassoc D Dp F Fp hD₁ hD₂ hF₁ hF₂

/-- Section 5.4, contractivity: if `N u = ‖τ_u F‖ ≥ 0` satisfies `N(u)² ≤ N(0) N(2u)` and is
uniformly bounded, then `N(u) ≤ N(0)` for all `u ≥ 0`. -/
theorem sec5_4_contractivity (N : ℝ → ℝ) (hN : ∀ u, 0 ≤ u → 0 ≤ N u)
    (hcs : ∀ u, 0 ≤ u → N u ^ 2 ≤ N 0 * N (2 * u)) (hbdd : ∃ C, ∀ u, 0 ≤ u → N u ≤ C) :
    ∀ u, 0 ≤ u → N u ≤ N 0 :=
  sec5_4_contractivity_proof N hN hcs hbdd

/-- Theorem 1.1, the gap law (end of Section 5.4): if `𝔪(b^{y_h} t) = b 𝔪(t)` for all `b > 0`
and `𝔪(-t) = 𝔪(t)`, then `𝔪(t) = |t|^{1/y_h} 𝔪(1)` for `t ≠ 0`. -/
theorem thm_1_1_gap_law (y : ℝ) (hy : 0 < y) (gap : ℝ → ℝ)
    (hscale : ∀ b, 0 < b → ∀ t, gap (b ^ y * t) = b * gap t) (hsymm : ∀ t, gap (-t) = gap t) :
    ∀ t, t ≠ 0 → gap t = |t| ^ (1 / y) * gap 1 :=
  thm_1_1_gap_law_proof y hy gap hscale hsymm

/-! ## Section 6: convergence of the mass -/

/-- Section 6.1: if `a(n) ≥ 0`, `a(n)² ≤ a(n-1) a(n+1)` for `n ≥ 1`, and
`limsup a(n)^{1/n} ≤ e^{-μ}` (in the form: for every `ν < μ`, eventually `a(n) ≤ e^{-νn}`),
then `a(n) ≤ a(0) e^{-nμ}` for all `n`, also when some term vanishes. -/
theorem sec6_1_logconvex_decay (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hlc : ∀ n, 1 ≤ n → a n ^ 2 ≤ a (n - 1) * a (n + 1)) (μ : ℝ)
    (hlim : ∀ ν, ν < μ → ∀ᶠ n : ℕ in atTop, a n ≤ Real.exp (-ν * n)) :
    ∀ n : ℕ, a n ≤ a 0 * Real.exp (-n * μ) :=
  sec6_1_logconvex_decay_proof a ha hlc μ hlim

/-- Section 6.2: if `P` is bounded on `[1/2, ∞)` and `P(r) ≤ P(r - β)/2 + C e^{-mr}` for `r ≥ 1`,
where `0 < β ≤ 1/2`, `m > 0` and `e^{mβ} < 2`, then `P(r) ≤ C' e^{-mr}` for `r ≥ 1/2`. -/
theorem sec6_2_recursion (P : ℝ → ℝ) (β m C : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hm : 0 < m)
    (hθ : Real.exp (m * β) < 2) (hbdd : ∃ B, ∀ r, 1 / 2 ≤ r → |P r| ≤ B)
    (hrec : ∀ r, 1 ≤ r → P r ≤ P (r - β) / 2 + C * Real.exp (-m * r)) :
    ∃ C' : ℝ, ∀ r, 1 / 2 ≤ r → P r ≤ C' * Real.exp (-m * r) :=
  sec6_2_recursion_proof P β m C hβ0 hβ1 hm hθ hbdd hrec

/-- Section 6.3, the choice of `r`: if `ν(1 + 2ρ) < m` then for all large `r`,
`C r⁶ e^{-mr} ≤ e^{-ν(1+2ρ)r}`. -/
theorem sec6_3_choice_of_r (C ν ρ m : ℝ) (h : ν * (1 + 2 * ρ) < m) :
    ∀ᶠ r : ℝ in atTop, C * r ^ 6 * Real.exp (-m * r) ≤ Real.exp (-(ν * (1 + 2 * ρ)) * r) :=
  sec6_3_choice_of_r_proof C ν ρ m h

/-! ## Theorems 1.2 and 1.3, Section 7: the magnetic scale and the equation of state

Common inputs: `s` (the normalization `R ↦ s_R`) is positive, continuous and strictly increasing
on `[1, ∞)` and regularly varying with index `y_h = 3 - Δ > 0` (equation (2.1), from the
zero-field input); `m` (the magnetization) is monotone on `[0, ∞)` with `m(0) ≥ 0`; and
`b_R m(1/s_R) → M > 0` (the limit `M` of Section 7.1, from Theorem 1.1 and (2.3)). -/

/-- Theorem 1.2, the exponent of the correlation length: if `c/R ≤ μ(1/s_R) ≤ C/R` for large `R`
(Section 4, at `t = 1`), then `log(1/μ(h)) / log(1/h) → 1/y_h` as `h ↓ 0`, i.e. the
correlation length `1/μ(h)` is `h^{-1/y_h + o(1)}`. -/
theorem thm_1_2_length_exponent (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ3 : Δ < 3) (s : ℝ → ℝ)
    (hs_pos : ∀ R, 1 ≤ R → 0 < s R) (hs_cont : ContinuousOn s (Ici 1))
    (hs_mono : StrictMonoOn s (Ici 1))
    (hs_rv : ∀ a, 0 < a → Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ yh Δ)))
    (mass : ℝ → ℝ) (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hmass : ∀ᶠ R in atTop, c / R ≤ mass (1 / s R) ∧ mass (1 / s R) ≤ C / R) :
    Tendsto (fun h => Real.log (1 / mass h) / Real.log (1 / h)) (𝓝[>] 0) (𝓝 (1 / yh Δ)) :=
  thm_1_2_length_exponent_proof Δ hΔ0 hΔ3 s hs_pos hs_cont hs_mono hs_rv mass c C hc hC hmass

/-- Theorem 1.3 and Section 7.1, the magnetization: `b_R m(t/s_R) → M t^p` for every `t > 0`,
locally uniformly on `(0, ∞)`, and `m(th)/m(h) → t^p` as `h ↓ 0` (so `m` varies regularly at
`0+` with exponent `p = 1/δ`). -/
theorem thm_1_3_magnetization (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ3 : Δ < 3) (s : ℝ → ℝ)
    (hs_pos : ∀ R, 1 ≤ R → 0 < s R) (hs_cont : ContinuousOn s (Ici 1))
    (hs_mono : StrictMonoOn s (Ici 1))
    (hs_rv : ∀ a, 0 < a → Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ yh Δ)))
    (m : ℝ → ℝ) (hm_mono : MonotoneOn m (Ici 0)) (hm0 : 0 ≤ m 0) (M : ℝ) (hM : 0 < M)
    (hM_lim : Tendsto (fun R => bScale s R * m (1 / s R)) atTop (𝓝 M)) :
    (∀ t, 0 < t → Tendsto (fun R => bScale s R * m (t / s R)) atTop (𝓝 (M * t ^ pExp Δ))) ∧
      TendstoLocallyUniformlyOn (fun R t => bScale s R * m (t / s R)) (fun t => M * t ^ pExp Δ)
        atTop (Ioi 0) ∧
      ∀ t, 0 < t → Tendsto (fun h => m (t * h) / m h) (𝓝[>] 0) (𝓝 (t ^ pExp Δ)) :=
  thm_1_3_magnetization_proof Δ hΔ0 hΔ3 s hs_pos hs_cont hs_mono hs_rv m hm_mono hm0 M hM hM_lim

/-- Theorem 1.3 and Section 7.1, the pressure: if `P' = m` on `(0, ∞)` and `P` is right
continuous at `0`, then `R³ [P(t/s_R) - P(0)] → M t^{1+p}/(1+p)` for every `t > 0`. -/
theorem thm_1_3_pressure (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ3 : Δ < 3) (s : ℝ → ℝ)
    (hs_pos : ∀ R, 1 ≤ R → 0 < s R) (hs_cont : ContinuousOn s (Ici 1))
    (hs_mono : StrictMonoOn s (Ici 1))
    (hs_rv : ∀ a, 0 < a → Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ yh Δ)))
    (m : ℝ → ℝ) (hm_mono : MonotoneOn m (Ici 0)) (hm0 : 0 ≤ m 0) (M : ℝ) (hM : 0 < M)
    (hM_lim : Tendsto (fun R => bScale s R * m (1 / s R)) atTop (𝓝 M)) (P : ℝ → ℝ)
    (hP : ∀ h, 0 < h → HasDerivAt P (m h) h) (hP0 : ContinuousWithinAt P (Ici 0) 0) :
    ∀ t, 0 < t → Tendsto (fun R => R ^ 3 * (P (t / s R) - P 0)) atTop
      (𝓝 (M / (1 + pExp Δ) * t ^ (1 + pExp Δ))) :=
  thm_1_3_pressure_proof Δ hΔ0 hΔ3 s hs_pos hs_cont hs_mono hs_rv m hm_mono hm0 M hM hM_lim P hP hP0

/-- Section 7.2, the Lee–Yang edge factor: for real `0 ≤ λ < 1` and complex `u`,
`|1 + λu|² - |λ + u|² = (1 - λ²)(1 - |u|²)`; hence `1 + λ(u + v) + uv ≠ 0` on the open
unit bidisk. -/
theorem sec7_2_edge_factor (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    (∀ u : ℂ, ‖1 + lam * u‖ ^ 2 - ‖lam + u‖ ^ 2 = (1 - lam ^ 2) * (1 - ‖u‖ ^ 2)) ∧
      ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → 1 + lam * (u + v) + u * v ≠ 0 :=
  sec7_2_edge_factor_proof lam h0 h1

/-- Section 7.2, the Asano contraction: if `A + Bu + Cv + Duv ≠ 0` on the open unit bidisk, then
`A ≠ 0`, `|D| ≤ |A|`, and `A + Dw ≠ 0` on the open unit disk. -/
theorem sec7_2_asano_contraction (A B C D : ℂ)
    (h : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → A + B * u + C * v + D * u * v ≠ 0) :
    A ≠ 0 ∧ ‖D‖ ≤ ‖A‖ ∧ ∀ w : ℂ, ‖w‖ < 1 → A + D * w ≠ 0 :=
  sec7_2_asano_contraction_proof A B C D h

/-- Section 7.2, the finite Lee–Yang theorem: for the ferromagnet on a finite graph with
`λ = e^{-2β} ∈ [0, 1)`, the partition function, after extraction of a nonvanishing exponential, is
the polynomial `Z(w) = ∑_{A ⊆ V} w^{|A|} λ^{|∂A|}` in `w = e^{-2h}`, where `|∂A|` counts the edges
with one end in `A` and one outside; every zero of `Z` has modulus one. -/
theorem sec7_2_finite_lee_yang {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    ∀ w : ℂ, (∑ A ∈ (Finset.univ : Finset V).powerset,
      w ^ A.card * (lam : ℂ) ^ (G.edgeFinset.filter fun e =>
        ¬ (e.toFinset ⊆ A) ∧ ¬ (e.toFinset ⊆ Aᶜ)).card) = 0 → ‖w‖ = 1 :=
  sec7_2_finite_lee_yang_proof G lam h0 h1

/-- Section 7.3, the beta integral: for `0 < α < 1` and real `M`, the unweighted limit density
`(M sin(πα)/π) x^{α-1}` on `(0, ∞)` (the density of the limit `ν` of the scaled measures `ν_R`;
the paper's `λ` is `(1 + x)⁻¹ dν`) has Stieltjes transform `∫ dν/(z + x) = M z^{α-1}` for every
`z > 0`, and mass `M sin(πα) u^α/(πα)` on `(0, u]`. For `M > 0` it is the density of a measure. -/
theorem sec7_3_beta_integral (α M : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ z, 0 < z → ∫ x in Ioi (0 : ℝ),
        M * Real.sin (Real.pi * α) / Real.pi * x ^ (α - 1) / (z + x) = M * z ^ (α - 1)) ∧
      ∀ u, 0 < u → ∫ x in Ioc (0 : ℝ) u, M * Real.sin (Real.pi * α) / Real.pi * x ^ (α - 1) =
        M * Real.sin (Real.pi * α) / (Real.pi * α) * u ^ α :=
  sec7_3_beta_integral_proof α M hα0 hα1

/-- Section 7.3, derivatives: if the derivatives of every order of `F_R(t) = b_R m(t/s_R)`
converge to those of `M t^p` at every `t > 0` (an input here, proved in the paper by Lee–Yang
analyticity), then `h^j m^{(j)}(h)/m(h) → p(p-1)⋯(p-j+1)` as `h ↓ 0`. -/
theorem sec7_3_derivatives (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ3 : Δ < 3) (s : ℝ → ℝ)
    (hs_pos : ∀ R, 1 ≤ R → 0 < s R) (hs_cont : ContinuousOn s (Ici 1))
    (hs_mono : StrictMonoOn s (Ici 1))
    (hs_rv : ∀ a, 0 < a → Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ yh Δ)))
    (m : ℝ → ℝ) (M : ℝ) (hM : 0 < M)
    (hderiv : ∀ j : ℕ, ∀ t, 0 < t →
      Tendsto (fun R => iteratedDeriv j (fun τ => bScale s R * m (τ / s R)) t) atTop
        (𝓝 (iteratedDeriv j (fun τ => M * τ ^ pExp Δ) t))) :
    ∀ j : ℕ, 1 ≤ j → Tendsto (fun h => h ^ j * iteratedDeriv j m h / m h) (𝓝[>] 0)
      (𝓝 (∏ i ∈ Finset.range j, (pExp Δ - i))) :=
  sec7_3_derivatives_proof Δ hΔ0 hΔ3 s hs_pos hs_cont hs_mono hs_rv m M hM hderiv

/-- Theorem 1.3 and Section 7.3, convergence of all derivatives: if for every compact interval
`[a, b] ⊂ (0, ∞)` the scaled magnetizations `b_R m(t/s_R)` extend, for all large `R`, to
holomorphic functions on a fixed complex neighbourhood of `[a, b]`, uniformly bounded there (the
analytic extension of Section 7.3, obtained in the paper from the Lee–Yang transform), then every
derivative of `b_R m(t/s_R)` and of `R³ [P(t/s_R) - P(0)]` converges locally uniformly on
`(0, ∞)` to the corresponding derivative of `M t^p` and of `M t^{1+p}/(1+p)`, and
`h^j m^{(j)}(h)/m(h) → p(p-1)⋯(p-j+1)` as `h ↓ 0`. -/
theorem thm_1_3_all_derivatives (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ3 : Δ < 3) (s : ℝ → ℝ)
    (hs_pos : ∀ R, 1 ≤ R → 0 < s R) (hs_cont : ContinuousOn s (Ici 1))
    (hs_mono : StrictMonoOn s (Ici 1))
    (hs_rv : ∀ a, 0 < a → Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ yh Δ)))
    (m : ℝ → ℝ) (hm_mono : MonotoneOn m (Ici 0)) (hm0 : 0 ≤ m 0) (M : ℝ) (hM : 0 < M)
    (hM_lim : Tendsto (fun R => bScale s R * m (1 / s R)) atTop (𝓝 M)) (P : ℝ → ℝ)
    (hP : ∀ h, 0 < h → HasDerivAt P (m h) h) (hP0 : ContinuousWithinAt P (Ici 0) 0)
    (hext : ∀ a b : ℝ, 0 < a → a < b →
      ∃ U : Set ℂ, IsOpen U ∧ (∀ t ∈ Icc a b, (t : ℂ) ∈ U) ∧
        ∃ B : ℝ, 0 < B ∧ ∃ F : ℝ → ℂ → ℂ, ∀ᶠ R in atTop,
          DifferentiableOn ℂ (F R) U ∧ (∀ z ∈ U, ‖F R z‖ ≤ B) ∧
          ∀ t ∈ Icc a b, F R t = ((bScale s R * m (t / s R) : ℝ) : ℂ)) :
    (∀ j : ℕ,
      TendstoLocallyUniformlyOn (fun R => iteratedDeriv j (fun t => bScale s R * m (t / s R)))
        (iteratedDeriv j (fun t : ℝ => M * t ^ pExp Δ)) atTop (Ioi 0) ∧
      TendstoLocallyUniformlyOn (fun R => iteratedDeriv j (fun t => R ^ 3 * (P (t / s R) - P 0)))
        (iteratedDeriv j (fun t : ℝ => M / (1 + pExp Δ) * t ^ (1 + pExp Δ))) atTop (Ioi 0)) ∧
      ∀ j : ℕ, 1 ≤ j → Tendsto (fun h => h ^ j * iteratedDeriv j m h / m h) (𝓝[>] 0)
        (𝓝 (∏ i ∈ Finset.range j, (pExp Δ - i))) :=
  thm_1_3_all_derivatives_proof Δ hΔ0 hΔ3 s hs_pos hs_cont hs_mono hs_rv m hm_mono hm0 M hM hM_lim P hP hP0 hext

/-- Corollary 7.1, first relation: if `b_R m(1/s_R) → M` and `R μ(1/s_R) → 𝔪(1) > 0`
(Proposition 6.1 at `t = 1`), then `h m(h) ξ_exp(h)³ → M/𝔪(1)³` as `h ↓ 0`, where
`ξ_exp = 1/μ`. -/
theorem cor_7_1_amplitude (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ3 : Δ < 3) (s : ℝ → ℝ)
    (hs_pos : ∀ R, 1 ≤ R → 0 < s R) (hs_cont : ContinuousOn s (Ici 1))
    (hs_mono : StrictMonoOn s (Ici 1))
    (hs_rv : ∀ a, 0 < a → Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ yh Δ)))
    (m : ℝ → ℝ) (M : ℝ) (hM_lim : Tendsto (fun R => bScale s R * m (1 / s R)) atTop (𝓝 M))
    (mass : ℝ → ℝ) (gap1 : ℝ) (hgap : 0 < gap1)
    (hmass : Tendsto (fun R => R * mass (1 / s R)) atTop (𝓝 gap1)) :
    Tendsto (fun h => h * m h * (1 / mass h) ^ 3) (𝓝[>] 0) (𝓝 (M / gap1 ^ 3)) :=
  cor_7_1_amplitude_proof Δ hΔ0 hΔ3 s hs_pos hs_cont hs_mono hs_rv m M hM_lim mass gap1 hgap hmass

/-! ## Section 8: the strict inequality between the two lengths -/

/-- Corollary 8.2 (proof), nonconstancy: if the time marginal `k` is continuous on `[0, ∞)`,
`k(s + u) ≤ e^{-mu} k(s)` for `s > 0`, `u ≥ 0`, and `k(0) - k(s) ≥ c s^{1-ε}` for `0 < s ≤ 1`
(`c > 0`, `0 < ε < 1`), then `e^{ms} k(s)` drops strictly between two positive times. -/
theorem cor_8_2_nonconstant (k : ℝ → ℝ) (m c ε : ℝ) (hm : 0 < m) (hc : 0 < c) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hk_cont : ContinuousOn k (Ici 0))
    (hgap : ∀ s, 0 < s → ∀ u, 0 ≤ u → k (s + u) ≤ Real.exp (-m * u) * k s)
    (hdrop : ∀ s, 0 < s → s ≤ 1 → c * s ^ (1 - ε) ≤ k 0 - k s) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ Real.exp (m * v) * k v < Real.exp (m * u) * k u :=
  cor_8_2_nonconstant_proof k m c ε hm hc hε0 hε1 hk_cont hgap hdrop

/-- Corollary 8.2: if `k ≥ 0` is integrable on `(0, ∞)`, `k(s + u) ≤ e^{-mu} k(s)` for `s > 0`,
`u ≥ 0`, and `e^{ms} k(s)` drops strictly between two positive times, then
`∫ s² k / ∫ k < 2/m²`; hence the limiting ratio `ξ₂/ξ_exp = m (∫ s² k / (2 ∫ k))^{1/2}` is
strictly less than one. -/
theorem cor_8_2_strict_length (k : ℝ → ℝ) (m : ℝ) (hm : 0 < m)
    (hk_nonneg : ∀ s, 0 < s → 0 ≤ k s) (hk_int : IntegrableOn k (Ioi 0))
    (hgap : ∀ s, 0 < s → ∀ u, 0 ≤ u → k (s + u) ≤ Real.exp (-m * u) * k s)
    (hstrict : ∃ u v : ℝ, 0 < u ∧ u < v ∧ Real.exp (m * v) * k v < Real.exp (m * u) * k u) :
    (∫ s in Ioi (0 : ℝ), s ^ 2 * k s) / (∫ s in Ioi (0 : ℝ), k s) < 2 / m ^ 2 ∧
      m * Real.sqrt ((∫ s in Ioi (0 : ℝ), s ^ 2 * k s) / (2 * ∫ s in Ioi (0 : ℝ), k s)) < 1 :=
  cor_8_2_strict_length_proof k m hm hk_nonneg hk_int hgap hstrict

end IsingMag

# What is proved, and what is outside the formalization

The paper constructs the scaling limit of the critical nearest-neighbour Ising model on `ℤ³` in a magnetic field: a Euclidean invariant, reflection-positive, non-Gaussian field with a positive mass gap (Theorem 1.1), with mixing on the magnetic scale (Theorem 1.2) and the magnetic equation of state, critical isotherm exponent and Lee–Yang zero scaling (Theorem 1.3). These constructions use infinite-volume Ising Gibbs states, their scaling limits as random tempered distributions and the Osterwalder–Schrader reconstruction of a Hilbert space and time evolution. Lean's mathematical library has tempered distributions and the four functions theorem, but not yet Ising Gibbs states or the Osterwalder–Schrader reconstruction, so the constructions themselves are not formalized here.

This folder proves selected deductions of the paper: steps where the paper turns its inputs into the stated exponents, limits and inequalities. An input that the paper takes from its references ([CFT], [DSS]) or derives from the unformalized constructions enters the Lean statement as an explicit hypothesis. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the paper's main claims and selected proof steps, each with its Lean theorem or the reason it is not formalized.

## How the paper's objects are written in Lean

- **Exponents** (`IsingMag/Defs/Exponents.lean`). `yh Δ = 3 − Δ`, `pExp Δ = Δ / y_h`, `deltaExp Δ = 1/p`, `alphaExp Δ = (1 + p)/2`, where `Δ` is the spin dimension of the zero-field limit.
- **The magnetic scale.** The normalization `R ↦ s_R` of equation (1.1) is a function `s : ℝ → ℝ`; `bScale s R = R³ / s_R` is `b_R`. Its inputs (positivity, continuity, strict monotonicity on `[1, ∞)`, and `s_{aR}/s_R → a^{y_h}`) are hypotheses.
- **Thermodynamics.** The magnetization `m`, the pressure `P`, the lattice mass `μ` and the time marginal `k` of Section 8 are real functions; the properties the paper proves for them with Ising machinery (monotonicity, `P' = m`, the limit `M`, log convexity, the gap inequality) are hypotheses of the rows that use them.
- **Limits.** `R → ∞` is `Filter.atTop`; `h ↓ 0` is `𝓝[>] 0`; locally uniform convergence on `(0, ∞)` is `TendstoLocallyUniformlyOn … (Set.Ioi 0)`.

## What is proved

Using only Lean's three standard axioms:

- **Section 1:** for `1/2 < Δ < 3/4`, the ranges of `y_h`, `p`, `δ = (3 − Δ)/Δ` and `α`.
- **Lemma 3.2 (proof):** the choice of `γ` and `J`, and both costs tend to zero.
- **Section 6.3:** the choice of `r` with `C r⁶ e^{−m_* r} ≤ e^{−ν(1+2ρ) r}`.
- **Section 7.2:** the Lee–Yang edge factor `1 + λ(u + v) + uv` does not vanish on the open unit bidisk, and the Asano contraction preserves nonvanishing; and the finite Lee–Yang theorem: for every finite simple graph and `0 ≤ λ < 1`, every zero of `Z(w) = ∑_{A ⊆ V} w^{|A|} λ^{|∂A|}` has modulus one.
- **Section 7.3:** the beta integral for the candidate limit density: the density `(M sin(πα)/π) x^{α−1}` has Stieltjes transform `M z^{α−1}` and mass `M sin(πα) u^α/(πα)` on `(0, u]`.

Given the paper's inputs as explicit hypotheses:

- **Theorem 1.1:** the gap law `𝔪(t) = |t|^{1/y_h} 𝔪(1)`, given the dilation identity and spin reversal.
- **Theorem 1.2:** the correlation length is `h^{−1/y_h + o(1)}` as `h ↓ 0`, given equation (2.1) and the bounds `c/R ≤ m_lat ≤ C/R`.
- **Theorem 1.3:** `b_R m(t/s_R) → M t^p` locally uniformly and `m(th)/m(h) → t^p`; `R³[P(t/s_R) − P(0)] → M t^{1+p}/(1+p)`; and, given bounded holomorphic extensions on complex neighbourhoods, locally uniform convergence of all derivatives of both, with `h^j m^{(j)}(h)/m(h) → p(p−1)⋯(p−j+1)`.
- **Equations (2.1), (2.2):** `b_{aR}/b_R → a^Δ`; `χ_L/χ_r ≤ C(L/r)^{2−ε}` and `b_r^{−2} ≍ A_r`.
- **Lemma 3.2 (proof):** the first cost is at most `C' K^{−ε/2+γ(1−ε)}`.
- **Section 3.3:** under the FKG lattice condition, every log cross ratio is at most `2B_*` in absolute value, also relative to the product of the marginals.
- **Section 4 and equation (4.1):** the lower bound of a log-convex sequence, and existence of the lattice mass in `[c/R, C/R]`.
- **Section 5.4:** `|Cov(D, E)| ≤ Cov(D⁺, E⁺)` under association, and contractivity of the time translations.
- **Sections 6.1 and 6.2:** `a_R(n) ≤ a_R(0) e^{−nμ_R}`, also when a term vanishes; and the recursion gives `P_*(r) ≤ C e^{−m_* r}`.
- **Corollary 7.1:** `h m(h) ξ_exp(h)³ → M/𝔪(1)³`.
- **Corollary 8.2:** `e^{m_* s} k(s)` is nonconstant, and `∫ s² k / ∫ k < 2/m_*²`, so `m_* (∫ s² k / (2 ∫ k))^{1/2} < 1`. That this quantity is the limiting ratio `ξ_2/ξ_exp` uses the second relation of Corollary 7.1 and rotation invariance (`∫ |x|² dΓ/(3Mp) = ∫ s² k / ∫ k`), which are inputs here, not formalized.

## Where a Lean proof takes another route

- **Section 7.3, the beta integral.** The Lean proof writes `1/(z + x)` as a Laplace integral, exchanges the integrals and uses Euler's reflection formula.
- **Corollary 8.2.** The paper compares two independent draws from the weighted exponential law; the Lean proof compares the weighted density with the exponential one at the crossing point `√2/m_*`.
- **Theorem 1.3, convergence of all derivatives.** The paper applies Cauchy's formula to the local uniform limit of the holomorphic extensions; the Lean proof obtains that limit from the uniform bound, Cauchy estimates and the real limit, by compactness and the identity theorem.

## What is outside the formalization

- Theorems 1.1 and 1.2 themselves: the construction, uniqueness, Euclidean invariance, reflection positivity and gap of `Φ_t`; the mixing estimate (1.2) and the pair bounds (1.3); equation (2.3) and infinite-volume uniqueness.
- Lemma 3.1 and the probabilistic statement of Lemma 3.2; Proposition 6.1; Proposition 8.1 and the sum rule (8.1); the second relation of Corollary 7.1.
- The identity between the pressure and the Lee–Yang measure, and the weak convergence of the weighted measures `λ_R`.
- The inputs from [CFT] and [DSS].

## How this release was checked

- `bash scripts/check.sh` exits with the three lines shown in [README.md](README.md).
- For each of the 26 theorems, `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` (see [AUDIT.md](AUDIT.md) for all 26; `PrintAxioms.lean` prints nine of them). For the theorems with the paper's inputs as hypotheses, this concerns the deduction; the hypotheses themselves are not proved.
- Lean's kernel replay re-checked every declaration of the library.
- The exported declarations were checked again in seven checker runs, and all seven passed: Lean's kernel in default and paranoid mode, Lean4Lean, con-leche, con-ron, and NanoDa (the bundled version and version 0.4.32, two runs of one implementation).
- `lake comparator`, in standard mode, in `--paranoid` mode, and in standard mode with NanoDa 0.4.32, ended with `Your solution is okay!` each time.

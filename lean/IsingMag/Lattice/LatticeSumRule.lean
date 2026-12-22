-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.FieldDerivative
public import IsingMag.Lattice.CumulantDerivative

/-!
# The sum rule on the lattice

* `spinCumulant β h z`: the joint cumulant of the spins at the sites `z 0, …, z (k - 1)` in the constant
  field `h`.
* `hasDerivAt_spinCumulant`: for `h > 0` its derivative in `h` is the sum over all sites `y` of the
  cumulants of the spins at `z 0, …, z (k - 1), y`.
* `iteratedDeriv_eq_tsum_spinCumulant`, `lattice_sum_rule`: the derivative of order `n` of the
  magnetization is the sum over `z 1, …, z n` of the cumulants of the spins at `0, z 1, …, z n`, if
  these cumulants are dominated by a summable function, locally uniformly in the field.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingMag

variable {β : ℝ}

/-- The joint cumulant of the spins at the sites `z i` in the constant field `h`. -/
noncomputable def spinCumulant (β h : ℝ) {k : ℕ} (z : Fin k → Site) : ℝ :=
  jointCumulant (fieldState β (constField h) : Measure (Site → Bool)) fun i σ => spin (σ (z i))

theorem isLocal_prod_spin {ι : Type*} (B : Finset ι) (z : ι → Site) :
    IsLocal fun σ => ∏ i ∈ B, spin (σ (z i)) := by
  classical
  exact isLocal_of_dependsOn (A := B.image z) fun σ τ h => Finset.prod_congr rfl fun i hi => by
    rw [h (z i) (Finset.mem_coe.mpr (Finset.mem_image_of_mem z hi))]

/-- The cumulant of one spin is its mean. -/
theorem spinCumulant_one (β h : ℝ) (z : Fin 1 → Site) :
    spinCumulant β h z = stateExpect β (constField h) fun σ => spin (σ (z 0)) := by
  have hatom : IsAtom (Finset.univ : Finset (Fin 1)) := by
    rw [Finset.univ_unique]; exact Finset.isAtom_singleton _
  let _ := hatom.uniqueFinpartition (P := Finpartition.indiscrete hatom.1)
  rw [spinCumulant, jointCumulant, Fintype.sum_unique]
  have hparts : (default : Finpartition (Finset.univ : Finset (Fin 1))).parts = {Finset.univ} := rfl
  rw [hparts]
  simp [stateExpect]

/-! ### Sums over the last site -/

/-- A summable function of `n + 1` sites is summable as a function of the first `n` sites and the last
site. -/
theorem summable_snoc {n : ℕ} {f : (Fin (n + 1) → Site) → ℝ} (hf : Summable f) :
    Summable fun p : (Fin n → Site) × Site => f (Fin.snoc p.1 p.2 : Fin (n + 1) → Site) :=
  ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ : Fin (n + 1) => Site)).summable_iff.mpr hf

/-- A sum over `n + 1` sites is a sum over the first `n` sites and the last site. -/
theorem tsum_snoc {n : ℕ} {f : (Fin (n + 1) → Site) → ℝ} (hf : Summable f) :
    ∑' z : Fin n → Site, ∑' y, f (Fin.snoc z y : Fin (n + 1) → Site) = ∑' w, f w := by
  rw [← ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ : Fin (n + 1) => Site)).tsum_eq f]
  exact (summable_snoc hf).tsum_prod.symm

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- **The derivative of a cumulant in the field.**  For `h > 0` it is the sum over all sites `y` of the
cumulants with the spin at `y` added. -/
theorem hasDerivAt_spinCumulant {n : ℕ} (z : Fin (n + 1) → Site) {h : ℝ} (hh : 0 < h) :
    Summable (fun y => spinCumulant β h (Fin.snoc z y : Fin (n + 2) → Site)) ∧
      HasDerivAt (fun h => spinCumulant β h z)
        (∑' y, spinCumulant β h (Fin.snoc z y : Fin (n + 2) → Site)) h := by
  let m : ℝ → Finset (Fin (n + 1)) → ℝ := fun h B =>
    stateExpect β (constField h) fun σ => ∏ i ∈ B, spin (σ (z i))
  let M : Site → Finset (Fin (n + 2)) → ℝ := fun y C =>
    stateExpect β (constField h) fun σ => ∏ i ∈ C, spin (σ ((Fin.snoc z y : Fin (n + 2) → Site) i))
  have hlast : ∀ i : Fin (n + 1), Fin.castSuccEmb i ≠ Fin.last (n + 1) := fun i =>
    (Fin.castSucc_lt_last i).ne
  have hnot : ∀ B : Finset (Fin (n + 1)), Fin.last (n + 1) ∉ B.map Fin.castSuccEmb := fun B hB => by
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp hB
    exact hlast i hi
  have hM : ∀ y B, M y (B.map Fin.castSuccEmb) = m h B := fun y B => by
    simp only [M, m, Finset.prod_map, Fin.coe_castSuccEmb, Fin.snoc_castSucc]
  have hcov : ∀ B y, M y (insert (Fin.last (n + 1)) (B.map Fin.castSuccEmb))
      - m h B * M y {Fin.last (n + 1)}
      = covar β (constField h) (fun σ => ∏ i ∈ B, spin (σ (z i))) fun σ => spin (σ y) := fun B y => by
    have h1 : (fun σ : Site → Bool => ∏ i ∈ insert (Fin.last (n + 1)) (B.map Fin.castSuccEmb),
        spin (σ ((Fin.snoc z y : Fin (n + 2) → Site) i)))
        = fun σ => (∏ i ∈ B, spin (σ (z i))) * spin (σ y) := by
      funext σ
      rw [Finset.prod_insert (hnot B), Finset.prod_map, mul_comm]
      simp only [Fin.coe_castSuccEmb, Fin.snoc_castSucc, Fin.snoc_last]
    have h2 : (fun σ : Site → Bool => ∏ i ∈ {Fin.last (n + 1)},
        spin (σ ((Fin.snoc z y : Fin (n + 2) → Site) i))) = fun σ => spin (σ y) := by
      funext σ
      rw [Finset.prod_singleton, Fin.snoc_last]
    rw [covar_eq _ _ (isLocal_prod_spin B z).continuous (continuous_spin_apply y)]
    simp only [M, m, h1, h2]
  have key := hasDerivAt_cumulantOf (e := Fin.castSuccEmb) (a := Fin.last (n + 1)) hlast
    (s := Finset.univ) Finset.univ_nonempty (m := m) (t := h) (M := M) hM
    (fun B => by
      simp only [hcov]
      exact summable_covar_spin hβ hplus (isLocal_prod_spin B z) hh)
    fun B => by
      simp only [hcov]
      exact hasDerivAt_stateExpect hβ hplus (isLocal_prod_spin B z) hh
  have huniv : insert (Fin.last (n + 1)) ((Finset.univ : Finset (Fin (n + 1))).map Fin.castSuccEmb)
      = Finset.univ := by
    rw [Fin.univ_castSuccEmb (n + 1), Finset.cons_eq_insert]
  rw [huniv] at key
  exact key

/-- **The sum rule on the lattice.**  Suppose that for all `1 ≤ j ≤ n` the cumulants of the spins at
`0, z 1, …, z j` are dominated by a summable function of `z`, uniformly for fields near each `h₀ > 0`.
Then the derivative of order `n` of the magnetization at `h > 0` is the sum of the cumulants of the
spins at `0, z 1, …, z n`. -/
theorem iteratedDeriv_eq_tsum_spinCumulant (n : ℕ)
    (hdecay : ∀ j, 1 ≤ j → j ≤ n → ∀ h₀ : ℝ, 0 < h₀ → ∃ U ∈ 𝓝 h₀, ∃ b : (Fin j → Site) → ℝ,
      Summable b ∧ ∀ h ∈ U, ∀ z, |spinCumulant β h (Fin.cons 0 z : Fin (j + 1) → Site)| ≤ b z)
    {h : ℝ} (hh : 0 < h) :
    iteratedDeriv n (fun h => stateExpect β (constField h) fun σ => spin (σ 0)) h
      = ∑' z : Fin n → Site, spinCumulant β h (Fin.cons 0 z : Fin (n + 1) → Site) := by
  induction n generalizing h with
  | zero =>
    rw [iteratedDeriv_zero, tsum_fintype, Fintype.sum_unique, spinCumulant_one]
    rfl
  | succ n ih =>
    obtain ⟨U, hU, b, hb, hle⟩ := hdecay (n + 1) (Nat.le_add_left 1 n) le_rfl h hh
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (Ioi_mem_nhds hh))
    have hcons : ∀ (z : Fin n → Site) (y : Site),
        (Fin.snoc (Fin.cons 0 z : Fin (n + 1) → Site) y : Fin (n + 2) → Site)
          = Fin.cons 0 (Fin.snoc z y : Fin (n + 1) → Site) := fun z y =>
      (Fin.cons_snoc_eq_snoc_cons (0 : Site) z y).symm
    have hb' := summable_snoc hb
    -- the magnetization of order `n` is differentiated term by term
    have hbase : Summable fun z : Fin n → Site =>
        spinCumulant β h (Fin.cons 0 z : Fin (n + 1) → Site) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Summable.of_finite
      · obtain ⟨V, hV, c, hc, hlec⟩ := hdecay n hn n.le_succ h hh
        exact Summable.of_norm_bounded hc (hlec h (mem_of_mem_nhds hV))
    have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball h r) (y₀ := h) (y := h)
      (g := fun (z : Fin n → Site) s => spinCumulant β s (Fin.cons 0 z : Fin (n + 1) → Site))
      (g' := fun z s => ∑' y, spinCumulant β s
        (Fin.snoc (Fin.cons 0 z : Fin (n + 1) → Site) y : Fin (n + 2) → Site))
      hb'.prod Metric.isOpen_ball (convex_ball h r).isPreconnected
      (fun z s hs => (hasDerivAt_spinCumulant hβ hplus _ (hball hs).2).2)
      (fun z s hs => tsum_of_norm_bounded (hb'.prod_factor z).hasSum fun y => by
        rw [hcons, Real.norm_eq_abs]
        exact hle s (hball hs).1 _)
      (Metric.mem_ball_self hr) hbase (Metric.mem_ball_self hr)
    have heq : iteratedDeriv n (fun h => stateExpect β (constField h) fun σ => spin (σ 0))
        =ᶠ[𝓝 h] fun s => ∑' z : Fin n → Site,
          spinCumulant β s (Fin.cons 0 z : Fin (n + 1) → Site) := by
      filter_upwards [Ioi_mem_nhds hh] with s hs
      exact ih (fun j h1 h2 => hdecay j h1 (h2.trans n.le_succ)) hs
    have hs : Summable fun w : Fin (n + 1) → Site =>
        spinCumulant β h (Fin.cons 0 w : Fin (n + 2) → Site) :=
      Summable.of_norm_bounded hb (hle h (mem_of_mem_nhds hU))
    rw [iteratedDeriv_succ, heq.deriv_eq, hd.deriv, ← tsum_snoc hs]
    simp only [hcons]

end State

/-- **The sum rule for the critical model**, for `k = n + 1` spins.  Suppose that for all
`1 ≤ j ≤ n` the cumulants of the spins at `0, z 1, …, z j` in the state `P_h` are dominated by a
summable function of `z`, uniformly for fields near each `h₀ > 0`.  Then the derivative of order `n` of
the magnetization `m(h)` at `h > 0` is the sum over `z` of the cumulants of the spins at
`0, z 1, …, z n`. -/
theorem lattice_sum_rule (hplus : Tendsto (plusMean criticalCoupling) atTop (𝓝 0)) (n : ℕ)
    (hdecay : ∀ j, 1 ≤ j → j ≤ n → ∀ h₀ : ℝ, 0 < h₀ → ∃ U ∈ 𝓝 h₀, ∃ b : (Fin j → Site) → ℝ,
      Summable b ∧ ∀ h ∈ U, ∀ z : Fin j → Site,
        |jointCumulant (criticalState h : Measure (Site → Bool))
          fun i σ => spin (σ ((Fin.cons 0 z : Fin (j + 1) → Site) i))| ≤ b z)
    {h : ℝ} (hh : 0 < h) :
    iteratedDeriv n stateMagnetization h
      = ∑' z : Fin n → Site, jointCumulant (criticalState h : Measure (Site → Bool))
          fun i σ => spin (σ ((Fin.cons 0 z : Fin (n + 1) → Site) i)) :=
  iteratedDeriv_eq_tsum_spinCumulant criticalCoupling_nonneg hplus n hdecay hh

end IsingMag

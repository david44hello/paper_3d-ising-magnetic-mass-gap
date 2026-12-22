-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.MassLimit

/-!
# The numbers in the main theorems are the same

* `mass_gap_unique`: a law `Φ_t` with `t ≠ 0` has only one mass gap.  So the number `m₁` in
  Theorems 1.1 and 1.2, Proposition 6.1 and Corollary 7.1 is the same.
* `tendsto_boxMean_stateMagnetization`: the magnetization `m(h)` of Theorem 1.3, a limit over finite
  boxes, is the mean `stateMagnetization h` in the infinite-volume state.  So the amplitude `M` in
  Theorem 1.3 and Corollary 7.1 is the same.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingMag

variable {Δ : ℝ}

/-- Given the printed results, the magnetic field at `t ≠ 0` has only one mass gap. -/
theorem mass_gap_unique (hin : CriticalInputs Δ) {t : ℝ} (ht : t ≠ 0) {m m' : ℝ}
    (h : HasMassGap (magneticLimit t) m) (h' : HasMassGap (magneticLimit t) m') : m = m' :=
  tendsto_nhds_unique (mass_limit hin ht h).1 (mass_limit hin ht h').1

/-- Given the printed results, the means of the central spin in free boxes converge to the mean in
infinite volume. -/
theorem tendsto_boxMean_stateMagnetization (hin : CriticalInputs Δ) (h : ℝ) :
    Tendsto (fun n => boxMean criticalCoupling (cube n) (fun _ => h) 0) atTop
      (𝓝 (stateMagnetization h)) :=
  tendsto_boxExpect_cube criticalCoupling_nonneg hin.basic.1 (fun _ => h)
    (continuous_spin_apply 0)

end IsingMag

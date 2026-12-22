-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.PinnedBlocks
public import IsingMag.Lattice.UniformMixing

/-!
# From block covariances to constant assignments (Section 6.2)

Lemma 3.1 is applied twice, first to a block spin and then to the indicator of a constant assignment.
The recursion over the distance turns the decay (6.2) of the block covariances into the decay (6.3)
of the ranges between constant assignments of two blocks.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {β ε K : ℝ}

/-- The conclusion of Lemma 3.1 for given constants. -/
def Oscillates (β : ℝ) (H : ℕ) (δ M κ : ℝ) : Prop :=
  ∀ (z : Site) (d : ℕ), 1 ≤ d → ∀ h : ℝ, 0 ≤ h →
    h ^ 2 * (((H * d : ℕ) : ℝ) ^ 6 * avg β (H * d)) ≤ κ →
    ∀ F : (Site → Bool) → ℝ, IsLocal F → Monotone F →
      DependsOn F ((closedCube z (H * d) : Finset Site) : Set Site)ᶜ →
      stateRange β (constField h) (closedCube z d) F
        ≤ δ * stateRange β (constField h) (closedCube z (H * d)) F
          + M * covar β (constField h) F (blockSpin (closedCube z d) (avg β d))

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (hA : AvgBounds β ε K)

include hβ hplus

/-- One application of Lemma 3.1 and of (3.7). -/
theorem range_step {H : ℕ} (hH : 2 ≤ H) {δ M κ c h : ℝ} (hδ : 0 ≤ δ) (hosc : Oscillates β H δ M κ)
    (hc : 0 ≤ c) (hfar : FarOdds β c)
    (hδc : δ * ((12 * (H : ℝ)) ^ 3 * (2 * (Real.exp c * (Real.exp c - 1)))) ≤ 1 / 4) (hh : 0 ≤ h)
    {a : ℕ} (ha : 1 ≤ a) (hsmall : h ^ 2 * (((H * a : ℕ) : ℝ) ^ 6 * avg β (H * a)) ≤ κ)
    {z : Site} (hz : (4 * (H : ℝ) + 1) * a < ‖z‖) {F : (Site → Bool) → ℝ} (hmono : Monotone F)
    (hdep : DependsOn F ((closedCube 0 a : Finset Site) : Set Site)) {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY : ∀ w, dist w z = 3 * (H : ℝ) * a → stateRange β (constField h) (closedCube w a) F ≤ Y) :
    stateRange β (constField h) (closedCube z a) F
      ≤ 1 / 4 * Y + M * covar β (constField h) F (blockSpin (closedCube z a) (avg β a)) := by
  have hF : IsLocal F := isLocal_of_dependsOn hdep
  have hH1 : 1 ≤ H := by omega
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH1
  have hoff : ∀ r : ℕ, r ≤ 4 * (H * a) →
      DependsOn F ((closedCube z r : Finset Site) : Set Site)ᶜ := fun r hr =>
    dependsOn_mono_set (fun x hx hx' => by
      have h1 := mem_closedCube.mp (mem_coe.mp hx)
      have h2 := mem_closedCube.mp (mem_coe.mp hx')
      have h3 := dist_triangle_left z 0 x
      have h4 : (r : ℝ) ≤ 4 * (H * a) := by exact_mod_cast hr
      rw [dist_zero_right] at h3
      nlinarith) hdep
  have h1 := hosc z a ha h hh hsmall F hF hmono (hoff _ (by omega))
  have h2 := stateRange_cube_le_general hβ hplus hc hfar (constField h) z hH1 ha hF hmono
    (hoff _ le_rfl) (Y := Y) (fun w hw => hY w (hw.trans (by push_cast; ring))) hY0
  have h3 := mul_le_mul_of_nonneg_left h2 hδ
  have h4 := mul_le_mul_of_nonneg_right hδc hY0
  calc _ ≤ _ := h1
    _ ≤ δ * ((12 * (H : ℝ)) ^ 3 * (2 * (Real.exp c * (Real.exp c - 1))) * Y) + _ :=
        add_le_add h3 le_rfl
    _ = δ * ((12 * (H : ℝ)) ^ 3 * (2 * (Real.exp c * (Real.exp c - 1)))) * Y + _ := by ring
    _ ≤ _ := add_le_add h4 le_rfl

include hA

/-- Translation invariance for the range of a block spin. -/
theorem stateRange_blockSpin_translate (h : ℝ) (z : Site) (a : ℕ) (s : ℝ) :
    stateRange β (constField h) (closedCube 0 a) (blockSpin (closedCube z a) s)
      = stateRange β (constField h) (closedCube (-z) a) (blockSpin (closedCube 0 a) s) := by
  have hmem : ∀ x : Site, x ∈ closedCube (-z) a ↔ x + z ∈ closedCube 0 a := fun x => by
    rw [mem_closedCube, mem_closedCube, dist_zero_right, dist_eq_norm, sub_neg_eq_add]
  have hmem' : ∀ x : Site, x ∈ closedCube 0 a ↔ x + z ∈ closedCube z a := fun x => by
    rw [mem_closedCube, mem_closedCube, dist_zero_right, dist_eq_norm, add_sub_cancel_right]
  have hagree : ∀ (e : Bool) (σ : Site → Bool),
      agreeOn (closedCube 0 a : Finset Site) (fun _ => e) (fun x => σ (x - z))
        = agreeOn (closedCube (-z) a : Finset Site) (fun _ => e) σ := by
    intro e σ
    have hiff : (∀ x ∈ ((closedCube 0 a : Finset Site) : Set Site), σ (x - z) = e)
        ↔ ∀ x ∈ ((closedCube (-z) a : Finset Site) : Set Site), σ x = e := by
      constructor
      · intro hx x hxz
        have h1 := hx (x + z) (mem_coe.mpr ((hmem x).mp (mem_coe.mp hxz)))
        rwa [add_sub_cancel_right] at h1
      · intro hx x hx0
        refine hx (x - z) (mem_coe.mpr ((hmem (x - z)).mpr ?_))
        rw [sub_add_cancel]; exact mem_coe.mp hx0
    by_cases hh : ∀ x ∈ ((closedCube 0 a : Finset Site) : Set Site), σ (x - z) = e
    · rw [agreeOn_of_agree (S := ((closedCube 0 a : Finset Site) : Set Site)) hh,
        agreeOn_of_agree (hiff.mp hh)]
    · rw [agreeOn_of_not (S := ((closedCube 0 a : Finset Site) : Set Site)) hh,
        agreeOn_of_not fun h' => hh (hiff.mpr h')]
  have hspin : ∀ σ : Site → Bool, blockSpin (closedCube z a) s (fun x => σ (x - z))
      = blockSpin (closedCube 0 a) s σ := by
    intro σ
    unfold blockSpin
    rw [card_closedCube, card_closedCube]
    congr 1
    refine Finset.sum_bij' (fun x _ => x - z) (fun x _ => x + z) (fun x hx => ?_) (fun x hx => ?_)
      (fun x _ => sub_add_cancel x z) (fun x _ => add_sub_cancel_right x z) fun x _ => rfl
    · rw [hmem', sub_add_cancel]; exact hx
    · exact (hmem' x).mp hx
  have hcZ : Continuous (blockSpin (closedCube z a) s) := by
    rw [hA.blockSpin_eq hβ β]
    exact (isLocal_of_dependsOn (dependsOn_linearSum _ _)).continuous
  rw [stateRange_eq_expect hβ hplus, stateRange_eq_expect hβ hplus]
  have h1 : ∀ e : Bool, stateExpect β (constField h)
      (fun σ => agreeOn (closedCube 0 a : Finset Site) (fun _ => e) σ * blockSpin (closedCube z a) s σ)
      = stateExpect β (constField h) fun σ =>
        agreeOn (closedCube (-z) a : Finset Site) (fun _ => e) σ * blockSpin (closedCube 0 a) s σ := by
    intro e
    refine (stateExpect_translate hβ hplus h z
      (F := fun σ => agreeOn (closedCube 0 a : Finset Site) (fun _ => e) σ
        * blockSpin (closedCube z a) s σ) ((continuous_agreeOn hβ hplus _ e).mul hcZ)).trans ?_
    exact congrArg _ (funext fun σ => by rw [hagree, hspin])
  have h2 : ∀ e : Bool, stateExpect β (constField h)
      (agreeOn (closedCube 0 a : Finset Site) fun _ => e)
      = stateExpect β (constField h) (agreeOn (closedCube (-z) a : Finset Site) fun _ => e) := by
    intro e
    rw [stateExpect_translate hβ hplus h z (continuous_agreeOn hβ hplus _ e)]
    exact congrArg _ (funext fun σ => hagree e σ)
  rw [h1, h1, h2, h2]

/-- The ranges of a block spin and of the constant assignments of the block at the origin over the
assignments of all blocks at distance at least `ρ` are at most `Y`. -/
def BlockRangeBound (β h M : ℝ) (a : ℕ) (ρ Y : ℝ) : Prop :=
  ∀ z : Site, ρ ≤ siteNorm z →
    4 * M * stateRange β (constField h) (closedCube z a) (blockSpin (closedCube 0 a) (avg β a)) ≤ Y ∧
    ∀ e : Bool, stateRange β (constField h) (closedCube z a) (signedAgree (closedCube 0 a) e)
      ≤ Y * stateExpect β (constField h) (agreeOn (closedCube 0 a : Finset Site) fun _ => e)

/-- One step of the recursion. -/
theorem blockRangeBound_step {H : ℕ} (hH : 2 ≤ H) {δ M κ c h : ℝ} (hδ : 0 ≤ δ) (hM : 1 ≤ M)
    (hosc : Oscillates β H δ M κ) (hc : 0 ≤ c) (hfar : FarOdds β c)
    (hδc : δ * ((12 * (H : ℝ)) ^ 3 * (2 * (Real.exp c * (Real.exp c - 1)))) ≤ 1 / 4) (hh : 0 ≤ h)
    {a : ℕ} (ha : 1 ≤ a) (hsmall : h ^ 2 * (((H * a : ℕ) : ℝ) ^ 6 * avg β (H * a)) ≤ κ) {ρ Y j : ℝ}
    (hρ : 2 * (4 * (H : ℝ) + 1) * a < ρ) (hY0 : 0 ≤ Y)
    (hY : BlockRangeBound β h M a (ρ - 6 * H * a) Y)
    (hj : ∀ z : Site, ρ ≤ siteNorm z → covar β (constField h) (blockSpin (closedCube 0 a) (avg β a))
      (blockSpin (closedCube z a) (avg β a)) ≤ j) :
    BlockRangeBound β h M a ρ (Y / 2 + 4 * M ^ 2 * j) := by
  have hM0 : 0 < M := by linarith
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  set Z := blockSpin (closedCube 0 a) (avg β a) with hZ
  have hlin : ∀ z : Site, blockSpin (closedCube z a) (avg β a)
      = linearSum (closedCube z a) fun _ => ((closedCube z a).card * √(avg β a))⁻¹ := fun z =>
    hA.blockSpin_eq hβ β _ _
  have hZm : ∀ z : Site, Monotone (blockSpin (closedCube z a) (avg β a)) := fun z => by
    rw [hlin z]; exact linearSum_mono _ fun x _ => by positivity
  have hZd : ∀ z : Site, DependsOn (blockSpin (closedCube z a) (avg β a))
      ((closedCube z a : Finset Site) : Set Site) := fun z => by
    rw [hlin z]; exact dependsOn_linearSum _ _
  have hnear : ∀ z : Site, ρ ≤ siteNorm z → ∀ w, dist w z = 3 * (H : ℝ) * a →
      ρ - 6 * H * a ≤ siteNorm w := by
    intro z hz w hw
    have h1 := siteNorm_add_le w (z - w)
    have h2 := siteNorm_le_two_mul (z - w)
    rw [← dist_eq_norm, dist_comm, hw] at h2
    rw [add_sub_cancel] at h1
    linarith
  have hlarge : ∀ z : Site, ρ ≤ siteNorm z → (4 * (H : ℝ) + 1) * a < ‖z‖ := fun z hz => by
    have := siteNorm_le_two_mul z
    linarith
  have hYj : ∀ z : Site, ρ ≤ siteNorm z → 0 ≤ j := fun z hz =>
    (covar_nonneg hβ hplus _ (isLocal_of_dependsOn (hZd 0)).continuous
      (isLocal_of_dependsOn (hZd z)).continuous (hZm 0) (hZm z)).trans (hj z hz)
  intro z hz
  have hj0 := hYj z hz
  refine ⟨?_, fun e => ?_⟩
  · have h1 := range_step hβ hplus hH hδ hosc hc hfar hδc hh ha hsmall (hlarge z hz) (hZm 0) (hZd 0)
      (Y := Y / (4 * M)) (by positivity) fun w hw => by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact (hY w (hnear z hz w hw)).1
    have h2 := mul_le_mul_of_nonneg_left (hj z hz) hM0.le
    calc 4 * M * stateRange β (constField h) (closedCube z a) Z
        ≤ 4 * M * (1 / 4 * (Y / (4 * M)) + M * j) :=
          mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl h2)) (by positivity)
      _ = Y / 4 + 4 * M ^ 2 * j := by field_simp
      _ ≤ _ := by linarith
  · set P := stateExpect β (constField h) (agreeOn (closedCube 0 a : Finset Site) fun _ => e) with hP
    have hP0 : 0 < P := stateExpect_agreeOn_pos' hβ hplus _ _ e
    have h1 := range_step hβ hplus hH hδ hosc hc hfar hδc hh ha hsmall (hlarge z hz)
      (signedAgree_mono (closedCube 0 a) e) (dependsOn_signedAgree (closedCube 0 a) e)
      (Y := Y * P) (by positivity) fun w hw => (hY w (hnear z hz w hw)).2 e
    have h2 := covar_signedAgree_le hβ hplus (constField h) (closedCube 0 a) e
      (isLocal_of_dependsOn (hZd z)).continuous (hZm z)
    rw [stateRange_blockSpin_translate hβ hplus hA] at h2
    have h3 := (hY (-z) (by rw [siteNorm_neg]; have : 0 ≤ 6 * (H : ℝ) * a := by positivity
                            linarith)).1
    have h4 : M * covar β (constField h) (signedAgree (closedCube 0 a) e)
        (blockSpin (closedCube z a) (avg β a)) ≤ 1 / 4 * Y * P := by
      calc _ ≤ M * (stateRange β (constField h) (closedCube (-z) a) Z * P) :=
            mul_le_mul_of_nonneg_left h2 hM0.le
        _ = 1 / 4 * (4 * M * stateRange β (constField h) (closedCube (-z) a) Z) * P := by ring
        _ ≤ 1 / 4 * Y * P := by gcongr
    have h5 : 0 ≤ 4 * M ^ 2 * j * P := by positivity
    calc _ ≤ _ := h1
      _ ≤ 1 / 4 * (Y * P) + 1 / 4 * Y * P := add_le_add le_rfl h4
      _ ≤ (Y / 2 + 4 * M ^ 2 * j) * P := by nlinarith

end State

/-- The constants of the recursion: `H`, `δ`, `M`, `κ` from Lemma 3.1, `c` from (3.7), the ratio `lam` of
the block radius to `R`, and a bound `B` for all ranges between separated blocks. -/
structure BlockConstants (t m : ℝ) (H : ℕ) (δ M κ c lam B : ℝ) : Prop where
  two_le : 2 ≤ H
  delta_nonneg : 0 ≤ δ
  one_le : 1 ≤ M
  oscillates : Oscillates criticalCoupling H δ M κ
  c_nonneg : 0 ≤ c
  far : FarOdds criticalCoupling c
  small : δ * ((12 * (H : ℝ)) ^ 3 * (2 * (Real.exp c * (Real.exp c - 1)))) ≤ 1 / 4
  lam_pos : 0 < lam
  lam_le : 2 * (4 * (H : ℝ) + 1) * lam < 1
  exp_le : Real.exp (m * (6 * H * lam)) < 3 / 2
  bound_pos : 0 < B
  bound : ∀ (g : Site → ℝ) (y z : Site) (a : ℕ), 1 ≤ a → 3 * (a : ℝ) ≤ dist y z →
    (∀ e : Bool, stateRange criticalCoupling g (closedCube z a) (signedAgree (closedCube y a) e)
      ≤ B * stateExpect criticalCoupling g (agreeOn (closedCube y a : Finset Site) fun _ => e)) ∧
    4 * M * stateRange criticalCoupling g (closedCube z a)
      (blockSpin (closedCube y a) (avg criticalCoupling a)) ≤ B
  good : ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ 1 ≤ blockRadius lam R ∧ 0 < criticalScale R ∧
    (t / criticalScale R) ^ 2 * (((H * blockRadius lam R : ℕ) : ℝ) ^ 6
      * avg criticalCoupling (H * blockRadius lam R)) ≤ κ

theorem exists_blockConstants {Δ : ℝ} (hin : CriticalInputs Δ) {t m : ℝ} (ht : 0 < t) :
    ∃ (H : ℕ) (δ M κ c lam B : ℝ), BlockConstants t m H δ M κ c lam B := by
  have hβ := criticalCoupling_nonneg
  obtain ⟨hplus, ε, K, hA⟩ := hin.basic
  have hK := hA.K_pos hβ
  obtain ⟨Θ, hΘ, hweak⟩ := exists_weakField hβ hin.limit.toZeroFieldMoments hin.plus hA ht le_rfl
  obtain ⟨-, -, c, -, -, hc, -, hfar⟩ := exists_odds_bounds hA hβ hin.odds
  obtain ⟨B₀, hB₀, hbase⟩ := exists_block_bounds hβ hplus hA hin.odds
  obtain ⟨H, hH, hoscH⟩ := exists_oscillation hβ hplus hA hin.oscillation
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  set Cc := (12 * (H : ℝ)) ^ 3 * (2 * (Real.exp c * (Real.exp c - 1))) with hCc
  have hCc0 : 0 ≤ Cc := by
    have : 0 ≤ Real.exp c - 1 := by linarith [Real.add_one_le_exp c]
    positivity
  set δ : ℝ := 1 / (4 * (Cc + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδc : δ * Cc ≤ 1 / 4 := by
    rw [hδ, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨M₀, κ, hM₀, hκ, hosc₀⟩ := hoscH δ hδ0
  set M := max M₀ 1 with hMdef
  have hM : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := by linarith
  have hosc : Oscillates criticalCoupling H δ M κ := by
    intro z d hd h hh hs F hF hmono hdep
    refine (hosc₀ z d hd h hh hs F hF hmono hdep).trans (add_le_add le_rfl ?_)
    refine mul_le_mul_of_nonneg_right (le_max_left _ _) ?_
    have hlin := hA.blockSpin_eq hβ criticalCoupling (closedCube z d) (avg criticalCoupling d)
    rw [hlin]
    exact covar_nonneg hβ hplus _ hF.continuous
      (isLocal_of_dependsOn (dependsOn_linearSum _ _)).continuous hmono
      (linearSum_mono _ fun x _ => by positivity)
  -- the size of the blocks
  obtain ⟨lam, hlam0, hlam1, hlam2, hlam3⟩ : ∃ lam : ℝ, 0 < lam ∧ 2 * (4 * (H : ℝ) + 1) * lam < 1 ∧
      Real.exp (m * (6 * H * lam)) < 3 / 2 ∧ K * Θ * (2 * H * lam) < κ := by
    have h1 : ∀ᶠ lam : ℝ in 𝓝[>] 0, 2 * (4 * (H : ℝ) + 1) * lam < 1 := by
      refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_)
      simp
    have h2 : ∀ᶠ lam : ℝ in 𝓝[>] 0, Real.exp (m * (6 * H * lam)) < 3 / 2 := by
      refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_)
      norm_num
    have h3 : ∀ᶠ lam : ℝ in 𝓝[>] 0, K * Θ * (2 * H * lam) < κ := by
      refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_)
      simpa using hκ
    obtain ⟨lam, h4, h5, h6, h7⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))
      (s := Set.Ioi 0)).and (h1.and (h2.and h3))).exists
    exact ⟨lam, h4, h5, h6, h7⟩
  have hH2 : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hBB : B₀ ≤ B₀ * (4 * M) := by nlinarith
  refine ⟨H, δ, M, κ, c, lam, B₀ * (4 * M), ⟨hH, hδ0.le, hM, hosc, hc, hfar, hδc, hlam0, hlam1, hlam2,
    by positivity, fun g y z a ha hyz => ⟨fun e => ((hbase g y z a ha hyz).1 e).trans
      (mul_le_mul_of_nonneg_right hBB (stateExpect_agreeOn_pos' hβ hplus _ _ e).le),
      (mul_le_mul_of_nonneg_left (hbase g y z a ha hyz).2 (by positivity)).trans
        (le_of_eq (mul_comm _ _))⟩, ?_⟩⟩
  -- all large `R` are good
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (1 / lam)] with R hR hRl
  have hR0 : (0 : ℝ) < R := by linarith
  have hlR : 1 ≤ lam * R := by rwa [div_le_iff₀ hlam0, mul_comm] at hRl
  have ha1 : 1 ≤ blockRadius lam R := one_le_floor hlR
  have hale : (blockRadius lam R : ℝ) ≤ lam * R := Nat.floor_le (by linarith)
  refine ⟨hR, ha1, blockScale_pos hβ hR, ?_⟩
  have hw := hweak t R le_rfl le_rfl hR
  have hN1 : 1 ≤ ⌊R⌋₊ := one_le_floor hR
  have hN0 : (0 : ℝ) < ⌊R⌋₊ := by exact_mod_cast hN1
  have hRN : R ≤ 2 * ⌊R⌋₊ := by
    have h1 := Nat.lt_floor_add_one R
    have h2 : (1 : ℝ) ≤ ⌊R⌋₊ := by exact_mod_cast hN1
    linarith
  have hratio : ((H * blockRadius lam R : ℕ) : ℝ) ≤ 2 * H * lam * ⌊R⌋₊ := by
    push_cast
    calc (H : ℝ) * blockRadius lam R ≤ H * (lam * R) := by gcongr
      _ ≤ H * (lam * (2 * ⌊R⌋₊)) := by gcongr
      _ = _ := by ring
  have hle : H * blockRadius lam R ≤ ⌊R⌋₊ := by
    have : ((H * blockRadius lam R : ℕ) : ℝ) ≤ ⌊R⌋₊ := by
      refine hratio.trans ?_
      have : 2 * (H : ℝ) * lam ≤ 1 := by nlinarith
      nlinarith
    exact_mod_cast this
  refine (field_scale_le_ratio hβ hA (Nat.one_le_iff_ne_zero.mpr (by positivity)) hle hw).trans ?_
  refine le_trans ?_ hlam3.le
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ hN0]
  exact hratio

/-- The recursion over the distance. -/
theorem BlockConstants.claim {Δ t m : ℝ} (hin : CriticalInputs Δ) (ht : 0 < t) (hm : 0 < m) {H : ℕ}
    {δ M κ c lam B C : ℝ} (hk : BlockConstants t m H δ M κ c lam B) (hC : 0 < C)
    (hJ : ∀ r : ℝ, 1 ≤ r → ∀ᶠ R : ℝ in atTop, ∀ z : Site, r * R ≤ siteNorm z →
      covar criticalCoupling (magField t R)
          (blockSpin (closedCube 0 (blockRadius lam R)) (avg criticalCoupling (blockRadius lam R)))
          (blockSpin (closedCube z (blockRadius lam R)) (avg criticalCoupling (blockRadius lam R)))
        ≤ C * Real.exp (-(m * r)))
    (n : ℕ) (r : ℝ) (hr : 1 + n * (6 * H * lam) ≤ r) : ∀ᶠ R : ℝ in atTop,
      BlockRangeBound criticalCoupling (t / criticalScale R) M (blockRadius lam R) (r * R)
        ((1 / 2) ^ n * B + 16 * M ^ 2 * C * Real.exp (-(m * r))) := by
  have hβ := criticalCoupling_nonneg
  obtain ⟨hplus, ε, K, hA⟩ := hin.basic
  obtain ⟨hH, hδ0, hM, hosc, hc, hfar, hδc, hlam0, hlam1, hlam2, hB0, hbase, hgood⟩ := hk
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hM0 : 0 < M := by linarith
  set b : ℝ := 6 * H * lam with hb
  have hb0 : 0 < b := by positivity
  -- distances of the blocks
  have hdist : ∀ R : ℝ, 1 ≤ R → ∀ r : ℝ, 1 ≤ r →
      2 * (4 * (H : ℝ) + 1) * blockRadius lam R < r * R := by
    intro R hR r hr
    have hale : (blockRadius lam R : ℝ) ≤ lam * R := Nat.floor_le (by positivity)
    calc 2 * (4 * (H : ℝ) + 1) * blockRadius lam R ≤ 2 * (4 * (H : ℝ) + 1) * (lam * R) := by gcongr
      _ = 2 * (4 * (H : ℝ) + 1) * lam * R := by ring
      _ < 1 * R := by gcongr
      _ ≤ r * R := by gcongr
  -- the recursion
  induction n generalizing r with
  | zero =>
    filter_upwards [hgood] with R hR z hz
    obtain ⟨hR1, ha1, -, -⟩ := hR
    have hr1 : 1 ≤ r := by simpa using hr
    have h1 := hdist R hR1 r hr1
    have h2 := siteNorm_le_two_mul z
    have ha0 : (0 : ℝ) < blockRadius lam R := by exact_mod_cast ha1
    have h3 : 3 * (blockRadius lam R : ℝ) ≤ dist 0 z := by
      rw [dist_zero_left]
      have hH2 : (2 : ℝ) ≤ H := by exact_mod_cast hH
      have h4 : 3 * (blockRadius lam R : ℝ) ≤ (4 * (H : ℝ) + 1) * blockRadius lam R :=
        mul_le_mul_of_nonneg_right (by linarith) ha0.le
      linarith
    obtain ⟨h4, h5⟩ := hbase (magField t R) 0 z _ ha1 h3
    have hE : 0 ≤ 16 * M ^ 2 * C * Real.exp (-(m * r)) := by positivity
    rw [pow_zero, one_mul]
    refine ⟨?_, fun e => (h4 e).trans (mul_le_mul_of_nonneg_right (by linarith)
      (stateExpect_agreeOn_pos' hβ hplus _ _ e).le)⟩
    exact h5.trans (by linarith)
  | succ n ih =>
    push_cast at hr
    have hn0 : (0 : ℝ) ≤ n * b := by positivity
    have hr1 : 1 ≤ r := by nlinarith
    filter_upwards [hgood, ih (r - b) (by linarith), hJ r hr1] with R hR hprev hcov
    obtain ⟨hR1, ha1, hs, hsmall⟩ := hR
    have hR0 : (0 : ℝ) < R := by linarith
    have hale : (blockRadius lam R : ℝ) ≤ lam * R := Nat.floor_le (by positivity)
    set Y := (1 / 2 : ℝ) ^ n * B + 16 * M ^ 2 * C * Real.exp (-(m * (r - b))) with hYdef
    have hY0 : 0 ≤ Y := by positivity
    have hprev' : BlockRangeBound criticalCoupling (t / criticalScale R) M (blockRadius lam R)
        (r * R - 6 * H * blockRadius lam R) Y := by
      intro z hz
      refine hprev z (le_trans ?_ hz)
      have : 6 * (H : ℝ) * blockRadius lam R ≤ b * R := by
        rw [hb]
        calc 6 * (H : ℝ) * blockRadius lam R ≤ 6 * H * (lam * R) := by gcongr
          _ = _ := by ring
      nlinarith
    have hstep := blockRangeBound_step hβ hplus hA hH hδ0 hM hosc hc hfar hδc
      (div_pos ht hs).le ha1 hsmall (hdist R hR1 r hr1) hY0 hprev' hcov
    intro z hz
    have hexp : Real.exp (-(m * (r - b))) ≤ 3 / 2 * Real.exp (-(m * r)) := by
      have : Real.exp (-(m * (r - b))) = Real.exp (m * b) * Real.exp (-(m * r)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hlam2.le (Real.exp_pos _).le
    have hle : Y / 2 + 4 * M ^ 2 * (C * Real.exp (-(m * r)))
        ≤ (1 / 2) ^ (n + 1) * B + 16 * M ^ 2 * C * Real.exp (-(m * r)) := by
      have h1 : 16 * M ^ 2 * C * Real.exp (-(m * (r - b)))
          ≤ 16 * M ^ 2 * C * (3 / 2 * Real.exp (-(m * r))) := by gcongr
      rw [hYdef, pow_succ (1 / 2 : ℝ) n]
      linarith
    obtain ⟨h1, h2⟩ := hstep z hz
    exact ⟨h1.trans hle, fun e => (h2 e).trans (mul_le_mul_of_nonneg_right hle
      (stateExpect_agreeOn_pos' hβ hplus _ _ e).le)⟩

/-- **(6.3).** -/
theorem exists_pinned_decay {Δ : ℝ} (hin : CriticalInputs Δ) {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    (hblock : ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 4 → BlockDecay t m lam) :
    ∃ lam : ℝ, 0 < lam ∧ PinnedDecay t m lam := by
  have hβ := criticalCoupling_nonneg
  obtain ⟨hplus, -⟩ := hin.basic
  obtain ⟨H, δ, M, κ, c, lam, B, hk⟩ := exists_blockConstants (m := m) hin ht
  have hlam0 := hk.lam_pos
  have hB0 := hk.bound_pos
  have hlam2 := hk.exp_le
  have hM0 : 0 < M := by linarith [hk.one_le]
  have hH2 : (2 : ℝ) ≤ H := by exact_mod_cast hk.two_le
  refine ⟨lam, hlam0, ?_⟩
  obtain ⟨C, hC, hJ⟩ := hblock lam hlam0 (by have := hk.lam_le; nlinarith)
  set b : ℝ := 6 * H * lam with hb
  have hb0 : 0 < b := by positivity
  -- the number of steps for a given `r`
  refine ⟨2 * Real.exp m * B + 16 * M ^ 2 * C, by positivity, fun r hr => ?_⟩
  set n := ⌊(r - 1) / b⌋₊ with hn
  have hq0 : 0 ≤ (r - 1) / b := div_nonneg (by linarith) hb0.le
  have hn1 : (n : ℝ) ≤ (r - 1) / b := Nat.floor_le hq0
  have hn2 : (r - 1) / b < n + 1 := Nat.lt_floor_add_one _
  have hnr : 1 + n * b ≤ r := by
    rw [le_div_iff₀ hb0] at hn1; linarith
  have hhalf : ((1 : ℝ) / 2) ^ n ≤ 2 * Real.exp m * Real.exp (-(m * r)) := by
    -- `exp (m b) ≤ 2`, so `2 ^ (-(n + 1)) ≤ exp (-m b (n + 1)) ≤ exp (-m (r - 1))`
    have h1 : ((1 : ℝ) / 2) ^ (n + 1) ≤ Real.exp (-(m * b)) ^ (n + 1) := by
      refine pow_le_pow_left₀ (by norm_num) ?_ _
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) (by linarith)
    have h2 : Real.exp (-(m * b)) ^ (n + 1) ≤ Real.exp m * Real.exp (-(m * r)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [div_lt_iff₀ hb0] at hn2
      push_cast
      nlinarith
    rw [pow_succ] at h1
    linarith
  filter_upwards [hk.claim hin ht hm hC hJ n r hnr] with R hR z hz e
  refine ((hR z hz).2 e).trans (mul_le_mul_of_nonneg_right ?_
    (stateExpect_agreeOn_pos' hβ hplus _ _ e).le)
  calc (1 / 2 : ℝ) ^ n * B + 16 * M ^ 2 * C * Real.exp (-(m * r))
      ≤ 2 * Real.exp m * Real.exp (-(m * r)) * B + 16 * M ^ 2 * C * Real.exp (-(m * r)) := by gcongr
    _ = _ := by ring

end IsingMag

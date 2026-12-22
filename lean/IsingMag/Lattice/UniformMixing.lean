-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingMag.Lattice.MixingBound
public import IsingMag.Lattice.PairEvents

/-!
# The printed form of (1.2)

`uniform_mixing` is the first clause of Theorem 1.2, and `pair_decay` is its consequence for the
covariance of two spins.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace IsingMag

variable {Δ : ℝ}

/-- The factor for the second set at the scale `R`. -/
def IsRealFactor (U : Set Site) (R q : ℝ) : Prop :=
  q = 1 ∨ ∃ (z : Site) (b : ℝ), 1 ≤ b ∧ b ≤ R ∧ (∀ u ∈ U, dist u z ≤ b) ∧
    q = √(realAverage criticalCorr R / realAverage criticalCorr b)

theorem measurable_flipSpins_cylinder (V : Set Site) :
    @Measurable _ _ (cylinderEvents V) (cylinderEvents V) flipSpins :=
  measurable_cylinderEvents_iff.mpr fun _ hx =>
    (measurable_of_countable not).comp (measurable_cylinderEvent_apply hx)

/-- The critical model satisfies the assumptions of the general estimates. -/
theorem CriticalInputs.basic (hin : CriticalInputs Δ) :
    Tendsto (plusMean criticalCoupling) atTop (𝓝 0) ∧
      ∃ ε K, AvgBounds criticalCoupling ε K :=
  ⟨tendsto_plusMean criticalCoupling_nonneg hin.limit.toZeroFieldMoments hin.plus,
    exists_avgBounds criticalCoupling_nonneg hin.pair hin.ratio⟩

/-- Two-sided bounds for the joint probability, for positive `t`. -/
theorem mixing_positive (hin : CriticalInputs Δ) {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t R : ℝ, t₀ ≤ t → t ≤ t₁ → 1 ≤ R →
      ∀ (x : Site) (a r q : ℝ) (V U : Set Site) (E F : Set (Site → Bool)),
        1 ≤ a → a ≤ R → (∀ v ∈ V, dist v x ≤ a) → C * R ≤ r → (∀ u ∈ U, r ≤ dist u x) →
        IsRealFactor U R q →
        MeasurableSet[cylinderEvents V] E → MeasurableSet[cylinderEvents U] F →
        Real.exp (-(C * √(realAverage criticalCorr R / realAverage criticalCorr a) * q
              * Real.exp (-(c * r / R))))
            * ((criticalState (t / criticalScale R) : Measure (Site → Bool)).real E
              * (criticalState (t / criticalScale R) : Measure (Site → Bool)).real F)
          ≤ (criticalState (t / criticalScale R) : Measure (Site → Bool)).real (E ∩ F) ∧
        (criticalState (t / criticalScale R) : Measure (Site → Bool)).real (E ∩ F)
          ≤ Real.exp (C * √(realAverage criticalCorr R / realAverage criticalCorr a) * q
              * Real.exp (-(c * r / R)))
            * ((criticalState (t / criticalScale R) : Measure (Site → Bool)).real E
              * (criticalState (t / criticalScale R) : Measure (Site → Bool)).real F) := by
  have hβ := criticalCoupling_nonneg
  obtain ⟨hplus, ε, K, hA⟩ := hin.basic
  have hK := hA.K_pos hβ
  have hK1 := hA.one_le
  obtain ⟨Θ, hΘ, hweak⟩ := exists_weakField hβ hin.limit.toZeroFieldMoments hin.plus hA ht₀ ht
  obtain ⟨lam, K₂, C₀, hC₀, hmix⟩ := exists_event_mixing hβ hplus hA hin.odds hin.oscillation hΘ
  obtain ⟨c, C', hc, hC', hsteps⟩ := exists_steps lam K₂ (C := C₀ * K ^ 2) (θ₀ := 1 / 2)
    (by positivity) (by norm_num)
  refine ⟨c, max C' (12 * (8 * K) ^ 2 * C'), hc, lt_max_of_lt_left hC',
    fun t R h0 h1 hR x a r q V U E F ha haR hV hr hU hq hE hF => ?_⟩
  set N := ⌊R⌋₊ with hN
  have hN1 : 1 ≤ N := one_le_floor hR
  have hNR : (N : ℝ) ≤ R := Nat.floor_le (by linarith)
  obtain ⟨L, hNL, hLlam, hL⟩ := hmix N hN1
  have hL1 : 1 ≤ L := hN1.trans hNL
  have hLR : (L : ℝ) ≤ lam * R := by
    calc (L : ℝ) ≤ ((lam * N : ℕ) : ℝ) := by exact_mod_cast hLlam
      _ = lam * N := by push_cast; ring
      _ ≤ lam * R := by gcongr
  obtain ⟨k, hk, hk1, hk2⟩ := hsteps R r L hR hL1 hLR
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hr)
  -- averages at real radii
  have hreal : ∀ b : ℝ, 1 ≤ b → b ≤ R → 1 ≤ ⌊b⌋₊ ∧ ⌊b⌋₊ ≤ L ∧
      √(avg criticalCoupling L / avg criticalCoupling ⌊b⌋₊)
        ≤ 8 * K * √(realAverage criticalCorr R / realAverage criticalCorr b) := by
    intro b hb hbR
    have hb1 : 1 ≤ ⌊b⌋₊ := one_le_floor hb
    refine ⟨hb1, (Nat.floor_le_floor hbR).trans hNL, ?_⟩
    obtain ⟨hR0, -, hR2⟩ := realAverage_le hβ hR
    obtain ⟨hb0, hb2, -⟩ := realAverage_le hβ hb
    have hab := avg_pos hβ hb1
    have hR0' : 0 < realAverage criticalCorr R := hR0
    have hb0' : 0 < realAverage criticalCorr b := hb0
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc avg criticalCoupling L / avg criticalCoupling ⌊b⌋₊
        ≤ K * (8 * realAverage criticalCorr R) / realAverage criticalCorr b := by
          refine div_le_div₀ (by positivity) ?_ hb0' hb2
          exact (hA.avg_le hβ hN1 hNL).trans (mul_le_mul_of_nonneg_left hR2 hK.le)
      _ = 8 * K * (realAverage criticalCorr R / realAverage criticalCorr b) := by ring
      _ ≤ (8 * K) ^ 2 * (realAverage criticalCorr R / realAverage criticalCorr b) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
  obtain ⟨ha1, haL, hsa⟩ := hreal a ha haR
  -- the factor of the second set
  obtain ⟨q', hq', hqq⟩ : ∃ q', IsExteriorFactor criticalCoupling U L q' ∧ q' ≤ 8 * K * q := by
    rcases hq with hq | ⟨z, b, hb, hbR, hz, hq⟩
    · exact ⟨1, Or.inl rfl, by rw [hq]; linarith⟩
    · obtain ⟨hb1, hbL, hsb⟩ := hreal b hb hbR
      exact ⟨_, Or.inr ⟨z, ⌊b⌋₊, hb1, hbL, fun u hu => dist_le_floor (hz u hu), rfl⟩,
        by rw [hq]; exact hsb⟩
  obtain ⟨hq'0, hq'K⟩ := hq'.bounds hA hβ
  obtain ⟨hs0, hsK⟩ : 0 ≤ √(avg criticalCoupling L / avg criticalCoupling ⌊a⌋₊) ∧
      √(avg criticalCoupling L / avg criticalCoupling ⌊a⌋₊) ≤ K := by
    have h2 : IsExteriorFactor criticalCoupling (∅ : Set Site) L
        √(avg criticalCoupling L / avg criticalCoupling ⌊a⌋₊) :=
      Or.inr ⟨0, ⌊a⌋₊, ha1, haL, by simp, rfl⟩
    exact h2.bounds hA hβ
  set s := √(avg criticalCoupling L / avg criticalCoupling ⌊a⌋₊) with hs
  set S := √(realAverage criticalCorr R / realAverage criticalCorr a) with hS
  set X := Real.exp (-(c * r / R)) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hpow : 0 < ((1 : ℝ) / 2) ^ k := by positivity
  set θ := C₀ * s * q' * (1 / 2) ^ k with hθ
  have hθ2 : θ ≤ 1 / 2 := by
    refine le_trans ?_ hk1
    calc θ ≤ C₀ * K * K * (1 / 2) ^ k := by rw [hθ]; gcongr
      _ = _ := by ring
  have hθX : 12 * θ ≤ max C' (12 * (8 * K) ^ 2 * C') * S * q * X := by
    have h2 : C₀ * (1 / 2) ^ k ≤ C' * X := by
      refine le_trans ?_ hk2
      have : 1 ≤ K ^ 2 := one_le_pow₀ hK1
      calc C₀ * (1 / 2) ^ k = C₀ * 1 * (1 / 2) ^ k := by ring
        _ ≤ _ := by gcongr
    have hq0 : 0 ≤ q := by
      have := hq'0.trans hqq
      by_contra h
      push Not at h
      nlinarith
    calc 12 * θ = 12 * (s * q' * (C₀ * (1 / 2) ^ k)) := by rw [hθ]; ring
      _ ≤ 12 * ((8 * K * S) * (8 * K * q) * (C' * X)) := by gcongr
      _ = 12 * (8 * K) ^ 2 * C' * S * q * X := by ring
      _ ≤ _ := by
          gcongr
          exact le_max_right _ _
  have hmain := hL (t / criticalScale R) (hweak t R h0 h1 hR) x ⌊a⌋₊ k V U q' E F ha1 haL
    (fun v hv => dist_le_floor (hV v hv)) hq' (fun u hu => hk.trans (hU u hu)) hE hF θ le_rfl hθ2
  have hPP : 0 ≤ (criticalState (t / criticalScale R) : Measure (Site → Bool)).real E
      * (criticalState (t / criticalScale R) : Measure (Site → Bool)).real F :=
    mul_nonneg measureReal_nonneg measureReal_nonneg
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hθX)) hPP).trans hmain.1,
    hmain.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hθX) hPP)⟩

/-- Two-sided bounds for the joint probability, for both signs of `t`. -/
theorem mixing_abs (hin : CriticalInputs Δ) {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t R : ℝ, t₀ ≤ |t| → |t| ≤ t₁ → 1 ≤ R →
      ∀ (x : Site) (a r q : ℝ) (V U : Set Site) (E F : Set (Site → Bool)),
        1 ≤ a → a ≤ R → (∀ v ∈ V, dist v x ≤ a) → C * R ≤ r → (∀ u ∈ U, r ≤ dist u x) →
        IsRealFactor U R q →
        MeasurableSet[cylinderEvents V] E → MeasurableSet[cylinderEvents U] F →
        Real.exp (-(C * √(realAverage criticalCorr R / realAverage criticalCorr a) * q
              * Real.exp (-(c * r / R))))
            * ((criticalState (t / criticalScale R) : Measure (Site → Bool)).real E
              * (criticalState (t / criticalScale R) : Measure (Site → Bool)).real F)
          ≤ (criticalState (t / criticalScale R) : Measure (Site → Bool)).real (E ∩ F) ∧
        (criticalState (t / criticalScale R) : Measure (Site → Bool)).real (E ∩ F)
          ≤ Real.exp (C * √(realAverage criticalCorr R / realAverage criticalCorr a) * q
              * Real.exp (-(c * r / R)))
            * ((criticalState (t / criticalScale R) : Measure (Site → Bool)).real E
              * (criticalState (t / criticalScale R) : Measure (Site → Bool)).real F) := by
  obtain ⟨hplus, -⟩ := hin.basic
  obtain ⟨c, C, hc, hC, h⟩ := mixing_positive hin ht₀ ht
  refine ⟨c, C, hc, hC, fun t R h0 h1 hR x a r q V U E F ha haR hV hr hU hq hE hF => ?_⟩
  rcases abs_choice t with ht' | ht'
  · rw [ht'] at h0 h1
    exact h t R h0 h1 hR x a r q V U E F ha haR hV hr hU hq hE hF
  · rw [ht'] at h0 h1
    have h2 := h (-t) R h0 h1 hR x a r q V U (flipSpins ⁻¹' E) (flipSpins ⁻¹' F) ha haR hV hr hU hq
      (measurable_flipSpins_cylinder V hE) (measurable_flipSpins_cylinder U hF)
    have hflip : ∀ G : Set (Site → Bool), MeasurableSet G →
        (criticalState (-t / criticalScale R) : Measure (Site → Bool)).real (flipSpins ⁻¹' G)
          = (criticalState (t / criticalScale R) : Measure (Site → Bool)).real G := by
      intro G hG
      have h3 := criticalState_flip hplus (-t / criticalScale R)
      rw [neg_div, neg_neg] at h3
      rw [← h3, ProbabilityMeasure.toMeasure_map, map_measureReal_apply measurable_flipSpins hG,
        neg_div]
    have hEm : MeasurableSet E := cylinderEvents_le_pi E hE
    have hFm : MeasurableSet F := cylinderEvents_le_pi F hF
    rw [← Set.preimage_inter, hflip E hEm, hflip F hFm, hflip _ (hEm.inter hFm)] at h2
    exact h2

/-- From two-sided bounds to the logarithm. -/
theorem abs_log_ratio_le {p e f T : ℝ} (he : 0 < e) (hf : 0 < f)
    (h1 : Real.exp (-T) * (e * f) ≤ p) (h2 : p ≤ Real.exp T * (e * f)) :
    0 < p ∧ |Real.log (p / (e * f))| ≤ T := by
  have hef : 0 < e * f := mul_pos he hf
  have hp : 0 < p := lt_of_lt_of_le (by positivity) h1
  refine ⟨hp, abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hef]; exact h1
  · rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hef]; exact h2

/-- **(1.2), uniform mixing on the magnetic scale.** -/
theorem uniform_mixing (hin : CriticalInputs Δ) {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t R : ℝ, t₀ ≤ |t| → |t| ≤ t₁ → 1 ≤ R →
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
              * Real.exp (-(c * r / R)) := by
  obtain ⟨c, C, hc, hC, h⟩ := mixing_abs hin ht₀ ht
  refine ⟨c, C, hc, hC, fun t R h0 h1 hR x a r V U E F ha haR _ hV hr hU hE hF hPE hPF => ?_⟩
  have h2 := h t R h0 h1 hR x a r 1 V U E F ha haR hV hr hU (Or.inl rfl) hE hF
  rw [mul_one] at h2
  have h3 := abs_log_ratio_le hPE hPF h2.1 h2.2
  refine ⟨h3.1, h3.2, fun z b hb hbR hz => ?_⟩
  have h4 := h t R h0 h1 hR x a r _ V U E F ha haR hV hr hU (Or.inr ⟨z, b, hb, hbR, hz, rfl⟩) hE hF
  exact (abs_log_ratio_le hPE hPF h4.1 h4.2).2

/-- The covariance of two far spins. -/
theorem pair_decay (hin : CriticalInputs Δ) : PairDecay := by
  intro t₀ t₁ ht₀ ht
  have hβ := criticalCoupling_nonneg
  obtain ⟨hplus, ε, K, hA⟩ := hin.basic
  have hK := hA.K_pos hβ
  obtain ⟨c, C, hc, hC, h⟩ := mixing_abs hin ht₀ ht
  have hone := realAverage_le hβ (le_refl (1 : ℝ))
  set A₁ := realAverage criticalCorr 1 with hA₁
  have hA₁0 : 0 < A₁ := hone.1
  set M : ℝ := C * (8 * K) with hM
  have hM0 : 0 < M := by positivity
  refine ⟨c, max C (4 * C / A₁ * Real.exp M), hc, lt_max_of_lt_left hC,
    fun t R h0 h1 hR x hx => ?_⟩
  set P := (criticalState (t / criticalScale R) : Measure (Site → Bool)) with hP
  have hR0 : (0 : ℝ) < R := by linarith
  have hAR : 0 < realAverage criticalCorr R := (realAverage_le hβ hR).1
  have hARK : realAverage criticalCorr R / A₁ ≤ 8 * K := by
    rw [div_le_iff₀ hA₁0]
    have h2 : realAverage criticalCorr R ≤ avg criticalCoupling ⌊R⌋₊ := (realAverage_le hβ hR).2.1
    have h3 := hA.avg_le hβ le_rfl (one_le_floor hR)
    have h4 : avg criticalCoupling 1 ≤ 8 * A₁ := by
      have h5 := hone.2.2
      rw [Nat.floor_one] at h5
      exact h5
    calc _ ≤ _ := h2
      _ ≤ _ := h3
      _ ≤ K * (8 * A₁) := mul_le_mul_of_nonneg_left h4 hK.le
      _ = _ := by ring
  let e : Site → Set (Site → Bool) := fun y => (fun σ : Site → Bool => σ y) ⁻¹' {true}
  have he : ∀ y : Site, MeasurableSet[cylinderEvents ({y} : Set Site)] (e y) := fun y =>
    (measurable_cylinderEvent_apply (X := fun _ : Site => Bool) (Set.mem_singleton y))
      (measurableSet_singleton true)
  have hem : ∀ y, MeasurableSet (e y) := fun y => cylinderEvents_le_pi _ (he y)
  have hbounds := h t R h0 h1 hR 0 1 ‖x‖ (√(realAverage criticalCorr R / A₁)) {0} {x} (e 0) (e x)
    le_rfl hR (by simp)
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hR0.le).trans hx)
    (by simp) (Or.inr ⟨x, 1, le_rfl, hR, by simp, rfl⟩) (he 0) (he x)
  set X := Real.exp (-(c * ‖x‖ / R)) with hX
  have hX1 : X ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ c * ‖x‖ / R := by positivity
    linarith)
  have hX0 : 0 < X := Real.exp_pos _
  set q := realAverage criticalCorr R / A₁ with hq
  have hq0 : 0 < q := div_pos hAR hA₁0
  set T := C * q * X with hT
  have hT0 : 0 ≤ T := by positivity
  have hTM : T ≤ M := by
    calc T ≤ C * q * 1 := by rw [hT]; gcongr
      _ ≤ M := by rw [mul_one, hM]; gcongr
  have hTeq : C * √q * √q * X = T := by rw [mul_assoc C, Real.mul_self_sqrt hq0.le]
  rw [hTeq] at hbounds
  have hPe : ∀ y, 0 ≤ P.real (e y) ∧ P.real (e y) ≤ 1 := fun y =>
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hpp0 : 0 ≤ P.real (e 0) * P.real (e x) := mul_nonneg (hPe 0).1 (hPe x).1
  have hpp1 : P.real (e 0) * P.real (e x) ≤ 1 := mul_le_one₀ (hPe 0).2 (hPe x).1 (hPe x).2
  have hexp : Real.exp T - 1 ≤ T * Real.exp M := by
    have h2 := Real.add_one_le_exp (-T)
    have h3 : Real.exp T * Real.exp (-T) = 1 := by rw [← Real.exp_add]; simp
    have h4 : Real.exp T - 1 ≤ T * Real.exp T := by nlinarith [Real.exp_pos T]
    exact h4.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hTM) hT0)
  have hcorr : |P.real (e 0 ∩ e x) - P.real (e 0) * P.real (e x)| ≤ T * Real.exp M := by
    rw [abs_le]
    have h2 : 1 - T ≤ Real.exp (-T) := by linarith [Real.add_one_le_exp (-T)]
    have h3 : 1 ≤ Real.exp M := Real.one_le_exp hM0.le
    constructor
    · have h4 := (mul_le_mul_of_nonneg_right h2 hpp0).trans hbounds.1
      nlinarith [mul_nonneg hT0 (by linarith : 0 ≤ Real.exp M - 1), mul_nonneg hT0 (sub_nonneg.mpr hpp1)]
    · have h4 := hbounds.2
      have h5 : 0 ≤ Real.exp T - 1 := by linarith [Real.add_one_le_exp T]
      nlinarith [mul_nonneg h5 (sub_nonneg.mpr hpp1)]
  -- the covariance of the spins is four times the one of the events
  have hcov : stateCov (t / criticalScale R) x
      = 4 * (P.real (e 0 ∩ e x) - P.real (e 0) * P.real (e x)) := by
    exact covar_spin_eq_events (constField (t / criticalScale R)) 0 x
  rw [hcov, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc 4 * |P.real (e 0 ∩ e x) - P.real (e 0) * P.real (e x)| ≤ 4 * (T * Real.exp M) := by gcongr
    _ = 4 * C / A₁ * Real.exp M * realAverage criticalCorr R * X := by rw [hT, hq]; ring
    _ ≤ _ := by
        gcongr
        exact le_max_right _ _

end IsingMag

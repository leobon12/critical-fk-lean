import CriticalFK.P404Excess

/-! Probability that a fixed time is close to a division of the translated grid. -/
noncomputable section
open scoped BigOperators ENNReal Classical
open MeasureTheory
namespace CriticalFK.P404
open CriticalFK.S21

theorem near_measurable (r : ℝ) (R : ℕ) (t : ℝ) : MeasurableSet {U | Near r R t U} := by
  have h : {U | Near r R t U} = ⋃ k : ℤ, {U | |t - U - k * r| < r / (R : ℝ) ^ 4} := by
    ext U; simp [Near]
  rw [h]
  refine (isOpen_iUnion fun k => ?_).measurableSet
  exact isOpen_lt (by fun_prop) continuous_const

theorem near_volume (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R) (j : ℕ) (t : ℝ) :
    volume ({U | Near (s.r j) s.R t U} ∩ Set.Ico 0 s.T) ≤
      ENNReal.ofReal (6 / (s.R : ℝ) ^ 4 * s.T) := by
  have hr := r_pos hT hR j
  obtain ⟨hρ0, hρ⟩ := small_radius hr hR
  set r := s.r j with hrd
  set δ := r / (s.R : ℝ) ^ 4 with hδ
  have hR0 : (0 : ℝ) < s.R := by exact_mod_cast (by omega : 0 < s.R)
  have hTr : s.T = (s.R : ℝ) ^ j * r := by rw [hrd]; unfold Scales.r; field_simp
  have hM : (1 : ℝ) ≤ (s.R : ℝ) ^ j :=
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ s.R))
  set I := Finset.Icc ⌈(t - s.T - δ) / r⌉ ⌊(t + δ) / r⌋ with hI
  have hsub : {U | Near r s.R t U} ∩ Set.Ico 0 s.T ⊆
      ⋃ k ∈ I, Set.Ioo (t - k * r - δ) (t - k * r + δ) := by
    rintro U ⟨⟨k, hk⟩, hU0, hUT⟩
    rw [← hδ, abs_lt] at hk
    refine Set.mem_iUnion₂.2 ⟨k, ?_, by constructor <;> linarith⟩
    rw [hI, Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hr, le_div_iff₀ hr]
    constructor <;> linarith
  have hcard : (I.card : ℝ) ≤ 3 * (s.R : ℝ) ^ j := by
    have h1 := Int.le_ceil ((t - s.T - δ) / r)
    have h2 := Int.floor_le ((t + δ) / r)
    have h3 : (t + δ) / r - (t - s.T - δ) / r = (s.R : ℝ) ^ j + 2 * (δ / r) := by
      rw [hTr]; field_simp; ring
    have h4 : δ / r ≤ 1 / 16 := by rw [div_le_iff₀ hr]; linarith
    rw [hI, Int.card_Icc]
    rcases le_total 0 (⌊(t + δ) / r⌋ + 1 - ⌈(t - s.T - δ) / r⌉) with h | h
    · have h5 : ((⌊(t + δ) / r⌋ + 1 - ⌈(t - s.T - δ) / r⌉).toNat : ℝ) =
          (⌊(t + δ) / r⌋ : ℝ) + 1 - ⌈(t - s.T - δ) / r⌉ := by
        have := Int.toNat_of_nonneg h
        exact_mod_cast congrArg (Int.cast : ℤ → ℝ) this
      rw [h5]; linarith
    · rw [Int.toNat_of_nonpos h]; push_cast; linarith
  calc _ ≤ volume (⋃ k ∈ I, Set.Ioo (t - k * r - δ) (t - k * r + δ)) := measure_mono hsub
    _ ≤ ∑ k ∈ I, volume (Set.Ioo (t - k * r - δ) (t - k * r + δ)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ k ∈ I, ENNReal.ofReal (2 * δ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Real.volume_Ioo]; congr 1; ring
    _ = ENNReal.ofReal (I.card * (2 * δ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (I.card : ℝ) * (2 * δ) ≤ 3 * (s.R : ℝ) ^ j * (2 * δ) :=
              mul_le_mul_of_nonneg_right hcard (by linarith)
          _ = _ := by rw [hTr, hδ]; ring

theorem near_grid (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R) (j : ℕ) (t : ℝ) :
    gridTranslation s.T {U | Near (s.r j) s.R t U} ≤ ENNReal.ofReal (6 / (s.R : ℝ) ^ 4) := by
  have h0 : ENNReal.ofReal s.T ≠ 0 := by simpa using hT
  rw [gridTranslation, Measure.smul_apply, Measure.restrict_apply (near_measurable _ _ _),
    smul_eq_mul]
  calc _ ≤ (ENNReal.ofReal s.T)⁻¹ * ENNReal.ofReal (6 / (s.R : ℝ) ^ 4 * s.T) := by
        gcongr; exact near_volume s hT hR j t
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), mul_comm, mul_assoc,
          ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, mul_one]

/-- The set of translations for which the node `v` is counted in `split`. -/
def splitSet {n : ℕ} (F : Leaves n) (s : Scales) (j : ℕ) (v : Fin n) : Set ℝ :=
  {U | ∃ c, F.center (s.r j) s.R j v = some c ∧ Near (s.r j) s.R (F.time c) U}

theorem splitSet_spec {n : ℕ} (F : Leaves n) (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R)
    (j : ℕ) (v : Fin n) : MeasurableSet (splitSet F s j v) ∧
      gridTranslation s.T (splitSet F s j v) ≤ ENNReal.ofReal (6 / (s.R : ℝ) ^ 4) := by
  unfold splitSet
  rcases h : F.center (s.r j) s.R j v with _ | c
  · simp
  · have e : {U | ∃ c', some c = some c' ∧ Near (s.r j) s.R (F.time c') U} =
        {U | Near (s.r j) s.R (F.time c) U} := by
      ext U
      exact ⟨fun ⟨c', h1, h2⟩ => by cases h1; exact h2, fun h => ⟨c, rfl, h⟩⟩
    rw [e]
    exact ⟨near_measurable _ _ _, near_grid s hT hR j _⟩

/-- Total number of split nodes, and its Markov bound. -/
theorem split_markov {n : ℕ} (F : Leaves n) (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R)
    (N : ℕ) :
    gridTranslation s.T {U | (∑ j ∈ Finset.range N, ((F.nodes (s.r j) j).card : ℝ)) / s.R <
      ∑ j ∈ Finset.range N, ((split F s j U).card : ℝ)} ≤
        ENNReal.ofReal (6 / (s.R : ℝ) ^ 3) := by
  have hR0 : (0 : ℝ) < s.R := by exact_mod_cast (by omega : 0 < s.R)
  set μ := gridTranslation s.T
  set M : ℝ := ∑ j ∈ Finset.range N, ((F.nodes (s.r j) j).card : ℝ) with hM
  have hsM : ∀ U, ∑ j ∈ Finset.range N, ((split F s j U).card : ℝ) ≤ M := fun U =>
    Finset.sum_le_sum fun j _ => by exact_mod_cast Finset.card_filter_le _ _
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rcases hM0.eq_or_lt with h0 | hpos
  · have : {U | M / s.R < ∑ j ∈ Finset.range N, ((split F s j U).card : ℝ)} = ∅ := by
      ext U
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have := hsM U
      rw [← h0] at this ⊢
      simpa using this
    rw [this]; simp
  let Y : ℝ → ℝ≥0∞ := fun U => ∑ j ∈ Finset.range N, ∑ v ∈ F.nodes (s.r j) j,
    (splitSet F s j v).indicator 1 U
  have hY : ∀ U, Y U = ENNReal.ofReal (∑ j ∈ Finset.range N, ((split F s j U).card : ℝ)) := by
    intro U
    rw [← Nat.cast_sum, ENNReal.ofReal_natCast, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [split, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [splitSet, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> simp
  have hYm : Measurable Y := Finset.measurable_fun_sum _ fun j _ =>
    Finset.measurable_fun_sum _ fun v _ =>
      measurable_one.indicator (splitSet_spec F s hT hR j v).1
  have hint : ∫⁻ U, Y U ∂μ ≤ ENNReal.ofReal (M * (6 / (s.R : ℝ) ^ 4)) := by
    calc _ = ∑ j ∈ Finset.range N, ∑ v ∈ F.nodes (s.r j) j, μ (splitSet F s j v) := by
          simp only [Y]
          rw [lintegral_finsetSum _ fun j _ => Finset.measurable_fun_sum _ fun v _ =>
            measurable_one.indicator (splitSet_spec F s hT hR j v).1]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_finsetSum _ fun v _ =>
            measurable_one.indicator (splitSet_spec F s hT hR j v).1]
          exact Finset.sum_congr rfl fun v _ =>
            lintegral_indicator_one (splitSet_spec F s hT hR j v).1
      _ ≤ ∑ j ∈ Finset.range N, ∑ _v ∈ F.nodes (s.r j) j,
            ENNReal.ofReal (6 / (s.R : ℝ) ^ 4) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun v _ =>
            (splitSet_spec F s hT hR j v).2
      _ = _ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          rw [← Finset.sum_mul, ENNReal.ofReal_mul hM0, hM, ← Nat.cast_sum, ← Nat.cast_sum,
            ENNReal.ofReal_natCast]
  have ha0 : ENNReal.ofReal (M / s.R) ≠ 0 := by
    simpa using div_pos hpos hR0
  calc _ ≤ μ {U | ENNReal.ofReal (M / s.R) ≤ Y U} := measure_mono fun U hU => by
        rw [Set.mem_ofPred_eq, hY]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hU)
    _ ≤ (∫⁻ U, Y U ∂μ) / ENNReal.ofReal (M / s.R) :=
        meas_ge_le_lintegral_div hYm.aemeasurable ha0 ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (M * (6 / (s.R : ℝ) ^ 4)) / ENNReal.ofReal (M / s.R) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_div_of_pos (div_pos hpos hR0)]
        congr 1
        field_simp

end CriticalFK.P404

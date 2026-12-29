import CriticalFK.P1397Entropy

/-! P1397: the entropy of the padded level average is at most a constant plus
(number of residue classes) times (log-density of the whole word) over (number of levels). -/
noncomputable section
open MeasureTheory Set Filter InformationTheory
open scoped ENNReal BigOperators
namespace CriticalFK.P1397

section Atoms
variable {Y : Type*} [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]
  [MeasurableSpace (Option (ℤ × Y))] [MeasurableSingletonClass (Option (ℤ × Y))]

omit [MeasurableSpace (Option (ℤ × Y))] [MeasurableSingletonClass (Option (ℤ × Y))] in
theorem avg_atom (L : Finset ℤ) (μ : ℤ → Measure Y) (i : ℤ) (y : Y) :
    avg L μ {(i, y)} = (L.card : ℝ≥0∞)⁻¹ * if i ∈ L then μ i {y} else 0 := by
  rw [avg, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  congr 1
  have h : ∀ j, (μ j).map (Prod.mk j) {(i, y)} = if j = i then μ i {y} else 0 := by
    intro j
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left rfl]; congr 1; ext z; simp
    · rw [ite_eq_right hj]
      have : Prod.mk j ⁻¹' {(i, y)} = (∅ : Set Y) := by ext z; simp [hj]
      rw [this, measure_empty]
  simp_rw [h]
  simp

omit [MeasurableSpace (Option (ℤ × Y))] [MeasurableSingletonClass (Option (ℤ × Y))] in
theorem avg_univ (L : Finset ℤ) (μ : ℤ → Measure Y) (h : ∀ i, μ i univ ≤ 1) :
    avg L μ univ ≤ 1 := by
  rw [avg, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  calc _ ≤ (L.card : ℝ≥0∞)⁻¹ * ∑ _i ∈ L, 1 := by
        gcongr with i
        rw [Measure.map_apply (measurable_of_countable _) .univ, preimage_univ]; exact h i
    _ ≤ 1 := by simp [ENNReal.inv_mul_le_one]

theorem padded_some (μ : Measure (ℤ × Y)) (x : ℤ × Y) : padded μ {some x} = μ {x} := by
  rw [padded, Measure.add_apply, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _), Measure.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  have : some ⁻¹' {some x} = ({x} : Set (ℤ × Y)) := by ext z; simp
  simp [this]

theorem padded_none (μ : Measure (ℤ × Y)) : padded μ {none} = 1 - μ univ := by
  rw [padded, Measure.add_apply, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _), Measure.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  have : some ⁻¹' {none} = (∅ : Set (ℤ × Y)) := by ext z; simp
  simp [this]

omit [MeasurableSingletonClass (Option (ℤ × Y))] in
theorem padded_univ {μ : Measure (ℤ × Y)} (h : μ univ ≤ 1) : padded μ univ = 1 := by
  rw [padded, Measure.add_apply, Measure.map_apply (measurable_of_countable _) .univ,
    preimage_univ, Measure.smul_apply, measure_univ (μ := Measure.dirac none), smul_eq_mul, mul_one]
  exact add_tsub_cancel_of_le h

theorem lintegral_padded_avg (L : Finset ℤ) (μ : ℤ → Measure Y) (F : Option (ℤ × Y) → ℝ≥0∞) :
    ∫⁻ x, F x ∂padded (avg L μ) = (L.card : ℝ≥0∞)⁻¹ * ∑ i ∈ L, ∫⁻ y, F (some (i, y)) ∂μ i +
      (1 - avg L μ univ) * F none := by
  rw [padded, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    lintegral_map (measurable_of_countable _) (measurable_of_countable _), avg,
    lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  congr 2
  exact Finset.sum_congr rfl fun i _ =>
    lintegral_map (measurable_of_countable _) (measurable_of_countable _)

end Atoms

section Main
variable {Ω W Y : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Y]
  [Countable Ω] [MeasurableSingletonClass Ω] [Countable W] [MeasurableSingletonClass W]
  [Countable Y] [MeasurableSingletonClass Y]
  [MeasurableSpace (Option (ℤ × Y))] [MeasurableSingletonClass (Option (ℤ × Y))]

theorem average_le {ν : Measure Ω} [IsProbabilityMeasure ν] {ρ : Measure W} {Φ : Ω → W} {K : ℝ}
    {M : ℤ → Set Ω} {Z : ℤ → Ω → Y} {R : ℤ → W → Y} {μ : ℤ → Measure Y}
    (hK : 0 ≤ K) (hν : ν.map Φ ≤ ENNReal.ofReal (Real.exp K) • ρ)
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) (L : Finset ℤ) (hL : L.Nonempty)
    (hZ : ∀ i ∈ L, ∀ᵐ ω ∂ν, ω ∈ M i → Z i ω = R i (Φ ω)) {m : ℕ} (hm : 0 < m)
    (hprod : ∀ S ⊆ L, (∀ i ∈ S, ∀ j ∈ S, i % (m : ℤ) = j % (m : ℤ)) → ∀ φ : ℤ → Y → ℝ≥0∞,
      ∫⁻ w, ∏ i ∈ S, φ i (R i w) ∂ρ ≤ ∏ i ∈ S, ∫⁻ y, φ i y ∂μ i) :
    klDiv (padded (avg L (masked ν M Z))) (padded ((1 / 2 : ℝ≥0∞) • avg L μ)) ≤
      5 + (L.card : ℝ≥0∞)⁻¹ * (m * (ENNReal.ofReal K + 1)) := by
  set Q := padded (avg L (masked ν M Z)) with hQ
  set P := padded ((1 / 2 : ℝ≥0∞) • avg L μ) with hP
  have hc0 : (L.card : ℝ≥0∞) ≠ 0 := by simpa using hL.ne_empty
  have hci : (L.card : ℝ≥0∞)⁻¹ ≠ 0 := by simp
  have hci' : (L.card : ℝ≥0∞)⁻¹ ≠ ∞ := by simpa using hL.ne_empty
  have hm1 : ∀ i, masked ν M Z i univ ≤ 1 := fun i => by
    rw [masked, Measure.map_apply (measurable_of_countable _) .univ, preimage_univ,
      Measure.restrict_apply_univ]
    exact prob_le_one
  have hq1 : avg L (masked ν M Z) univ ≤ 1 := avg_univ L _ hm1
  have hp1 : ((1 / 2 : ℝ≥0∞) • avg L μ) univ ≤ 1 / 2 := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_right' (avg_univ L μ fun i => (hμ i).measure_univ.le)
  have hp2 : ((1 / 2 : ℝ≥0∞) • avg L μ) univ ≤ 1 := hp1.trans (by norm_num)
  have hQu : Q univ = 1 := padded_univ hq1
  have hPu : P univ = 1 := padded_univ hp2
  have : IsFiniteMeasure Q := ⟨by rw [hQu]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure P := ⟨by rw [hPu]; exact ENNReal.one_lt_top⟩
  have hPn : 1 / 2 ≤ P {none} := by
    rw [hP, padded_none]
    refine le_trans (le_of_eq ?_) (tsub_le_tsub_left hp1 1)
    rw [one_div, ENNReal.one_sub_inv_two]
  have hQs : ∀ i ∈ L, ∀ y, Q {some (i, y)} = (L.card : ℝ≥0∞)⁻¹ * masked ν M Z i {y} := by
    intro i hi y; rw [hQ, padded_some, avg_atom, ite_eq_left hi]
  have hPs : ∀ i ∈ L, ∀ y, P {some (i, y)} = (L.card : ℝ≥0∞)⁻¹ * (1 / 2 * μ i {y}) := by
    intro i hi y
    rw [hP, padded_some, Measure.smul_apply, avg_atom, ite_eq_left hi, smul_eq_mul]; ring
  -- a level law charges no atom outside its reference
  have hac : ∀ i ∈ L, ∀ y, μ i {y} = 0 → masked ν M Z i {y} = 0 := by
    intro i hi y h0
    have h1 := masked_lintegral_le (M := M) (({y} : Set Y).indicator 1) i (hZ i hi)
    rw [lintegral_indicator_one (measurableSet_singleton y)] at h1
    have h2 := hprod {i} (by simpa using hi) (by simp) fun _ => ({y} : Set Y).indicator 1
    simp only [Finset.prod_singleton] at h2
    rw [lintegral_indicator_one (measurableSet_singleton y), h0] at h2
    have h3 := lintegral_mono' hν (le_refl fun w => ({y} : Set Y).indicator (1 : Y → ℝ≥0∞) (R i w))
    rw [lintegral_smul_measure, le_antisymm h2 zero_le, smul_zero] at h3
    exact le_antisymm (h1.trans h3) zero_le
  have hQP : Q ≪ P := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    rw [← biUnion_of_singleton s]
    refine (measure_biUnion_null_iff (Set.to_countable s)).2 fun x hx => ?_
    have hx0 : P {x} = 0 := measure_mono_null (singleton_subset_iff.2 hx) hs
    rcases x with _ | ⟨i, y⟩
    · rw [hx0] at hPn; simp at hPn
    · by_cases hi : i ∈ L
      · rw [hPs i hi, mul_eq_zero, mul_eq_zero] at hx0
        rw [hQs i hi, hac i hi y (by simpa [hci] using hx0), mul_zero]
      · rw [hQ, padded_some, avg_atom, ite_eq_right hi, mul_zero]
  refine (klDiv_le Q P hQP).trans ?_
  rw [hPu, hQ, lintegral_padded_avg]
  have hnone : (1 - avg L (masked ν M Z) univ) *
      ENNReal.ofReal (Real.log (1 + (Q {none} / P {none}).toReal)) ≤ 2 := by
    refine (mul_le_of_le_one_left' tsub_le_self).trans ?_
    have h1 : Q {none} / P {none} ≤ 2 := by
      calc _ ≤ (1 : ℝ≥0∞) / (1 / 2) :=
            ENNReal.div_le_div ((measure_mono (subset_univ _)).trans hQu.le) hPn
        _ = 2 := by simp
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_toReal_le.trans h1)
    have := Real.log_le_sub_one_of_pos
      (show 0 < 1 + (Q {none} / P {none}).toReal by positivity)
    linarith
  have hlev : ∀ i ∈ L, ∀ y, ENNReal.ofReal (Real.log (1 +
      (Q {some (i, y)} / P {some (i, y)}).toReal)) =
        ENNReal.ofReal (Real.log (dens ν M Z μ i y).toReal) := by
    intro i hi y
    have e : Q {some (i, y)} / P {some (i, y)} = 2 * (masked ν M Z i {y} / μ i {y}) := by
      have h2 : (1 / 2 : ℝ≥0∞)⁻¹ = 2 := by simp
      rw [hQs i hi, hPs i hi, ENNReal.mul_div_mul_left _ _ hci hci', div_eq_mul_inv,
        ENNReal.mul_inv (by simp) (by simp), h2, div_eq_mul_inv]
      ring
    have hf : 2 * (masked ν M Z i {y} / μ i {y}) ≠ ∞ := by
      refine ENNReal.mul_ne_top (by simp) ?_
      by_cases h0 : μ i {y} = 0
      · rw [hac i hi y h0, h0]; simp
      · exact ENNReal.div_ne_top
          (((measure_mono (subset_univ _)).trans (hm1 i)).trans_lt ENNReal.one_lt_top).ne h0
    rw [e, dens, ENNReal.toReal_add ENNReal.one_ne_top hf, ENNReal.toReal_one]
  -- sum over the residue classes
  set J : ℤ → ℝ≥0∞ := fun i =>
    ∫⁻ y, ENNReal.ofReal (Real.log (dens ν M Z μ i y).toReal) ∂masked ν M Z i
  have hsum : ∑ i ∈ L, J i ≤ m * (ENNReal.ofReal K + 1) + 2 * L.card := by
    have hmaps : ∀ l ∈ L, l % (m : ℤ) ∈ Finset.Ico (0 : ℤ) m := fun l _ =>
      Finset.mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.card_eq_sum_card_fiberwise hmaps]
    calc _ ≤ ∑ r ∈ Finset.Ico (0 : ℤ) m, (ENNReal.ofReal K + 1 +
          2 * ((L.filter fun l => l % (m : ℤ) = r).card : ℝ≥0∞)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hS : (L.filter fun l => l % (m : ℤ) = r) ⊆ L := Finset.filter_subset _ _
          refine (class_le hK hν _ hμ (fun i hi => hZ i (hS hi)) (hprod _ hS ?_)).trans_eq
            (by ring)
          intro i hi j hj
          rw [(Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2]
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Int.card_Ico, ← Finset.mul_sum]
          simp [mul_add]
  have h5 : ∑ i ∈ L, ∫⁻ y, ENNReal.ofReal (Real.log (1 +
      (Q {some (i, y)} / P {some (i, y)}).toReal)) ∂masked ν M Z i = ∑ i ∈ L, J i :=
    Finset.sum_congr rfl fun i hi => lintegral_congr (hlev i hi)
  rw [h5]
  calc _ ≤ 1 + ((L.card : ℝ≥0∞)⁻¹ * (m * (ENNReal.ofReal K + 1) + 2 * L.card) + 2) := by gcongr
    _ = 1 + ((L.card : ℝ≥0∞)⁻¹ * (m * (ENNReal.ofReal K + 1)) +
          2 * ((L.card : ℝ≥0∞)⁻¹ * L.card) + 2) := by ring
    _ = _ := by
        rw [ENNReal.inv_mul_cancel hc0 (by simp)]
        ring

end Main

end CriticalFK.P1397

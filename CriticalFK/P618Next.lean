import CriticalFK.P618Count

/-! P618: below every loop around 0 there is a next one, at a positive distance. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Classical

namespace CriticalFK.P618
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior mapCollection)
open S08 (ChainShape chainCampbell surroundsZero logRadius loopSpan nextDrop)

/-- Number of the loops around 0 with logarithmic radius in `A`. -/
def num (A : Set ℝ) (Γ : LoopCollection) : ℝ≥0∞ := Sm (fun L => A.indicator 1 (logRadius L)) Γ

theorem measurable_num {A : Set ℝ} (hA : MeasurableSet A) : Measurable (num A) :=
  measurable_Sm ((measurable_one.indicator hA).comp P170.measurable_logRadius)

theorem num_eq (A : Set ℝ) (Γ : LoopCollection) :
    num A Γ = ∑' i : Occurrence Γ, {i : Occurrence Γ | surroundsZero (occurrenceLoop i) ∧ logRadius (occurrenceLoop i) ∈ A}.indicator 1 i := by
  refine tsum_congr fun i => ?_
  by_cases h1 : surroundsZero (occurrenceLoop i) <;> by_cases h2 : logRadius (occurrenceLoop i) ∈ A <;> simp [indicator, h1, h2]

theorem num_zero {A : Set ℝ} {Γ : LoopCollection} :
    num A Γ = 0 ↔ ∀ i : Occurrence Γ, surroundsZero (occurrenceLoop i) → logRadius (occurrenceLoop i) ∉ A := by
  rw [num_eq, ENNReal.tsum_eq_zero]
  refine forall_congr' fun i => ?_
  by_cases h1 : surroundsZero (occurrenceLoop i) <;> by_cases h2 : logRadius (occurrenceLoop i) ∈ A <;> simp [indicator, h1, h2]

theorem num_finite {A : Set ℝ} {Γ : LoopCollection} (h : num A Γ ≠ ⊤) :
    {i : Occurrence Γ | surroundsZero (occurrenceLoop i) ∧ logRadius (occurrenceLoop i) ∈ A}.Finite := by
  rw [num_eq] at h
  refine (ENNReal.finite_const_le_of_tsum_ne_top h one_ne_zero).subset fun i hi => ?_
  show (1 : ℝ≥0∞) ≤ _
  rw [indicator_of_mem hi]; rfl

theorem num_shift {Γ : LoopCollection} (hΓ : AllNice Γ) (a q : ℝ) :
    num (Iio q) (mapCollection (dil a) Γ) = 0 ↔ num (Iio (q - a)) Γ = 0 := by
  obtain ⟨e, he⟩ := ST3.mapCollection_spec (dil a) Γ
  rw [num_zero, num_zero, ← e.forall_congr_right]
  refine forall_congr' fun i => ?_
  rw [he, around_map]
  refine forall_congr' fun hi => ?_
  rw [(hΓ i hi).logr, mem_Iio, mem_Iio, lt_sub_iff_add_lt]

variable (h : S43.U6_1a) (hW : S43.WholePlane) (hM : S43.WholePlaneMobius) (hN : S49.LoopNames) (hE : S49.E1_loops)

include hW hM hN in
/-- The absence of loops below a level does not depend on the level. -/
theorem none_below : ∀ᵐ Γ ∂S49.whole, ∀ q r : ℚ, num (Iio (q : ℝ)) Γ = 0 → num (Iio (r : ℝ)) Γ = 0 := by
  have hm : ∀ q : ℝ, MeasurableSet {Γ : LoopCollection | num (Iio q) Γ = 0} := fun q => measurable_num measurableSet_Iio (measurableSet_singleton 0)
  have hprob : ∀ q r : ℝ, S49.whole {Γ | num (Iio q) Γ = 0} = S49.whole {Γ | num (Iio r) Γ = 0} := fun q r => by
    conv_lhs => rw [← whole_dil hM hN (q - r)]
    rw [Measure.map_apply (ST3.mapCollection_continuous _).measurable (hm q)]
    refine measure_congr ?_
    filter_upwards [all_nice hW hM hN] with Γ hΓ
    refine propext ((num_shift hΓ (q - r) q).trans ?_)
    rw [sub_sub_cancel]
  refine ae_all_iff.2 fun q => ae_all_iff.2 fun r => ?_
  rcases le_total r q with hrq | hqr
  · refine ae_of_all _ fun Γ h0 => num_zero.2 fun i hi hlt => num_zero.1 h0 i hi ?_
    have : (r : ℝ) ≤ q := Rat.cast_le.2 hrq
    exact (mem_Iio.1 hlt).trans_le this
  · have hsub : {Γ : LoopCollection | num (Iio (r : ℝ)) Γ = 0} ⊆ {Γ | num (Iio (q : ℝ)) Γ = 0} := fun Γ h0 =>
      num_zero.2 fun i hi hlt => num_zero.1 h0 i hi ((mem_Iio.1 hlt).trans_le (Rat.cast_le.2 hqr))
    have := ae_eq_of_subset_of_measure_ge hsub (hprob q r).le (hm r).nullMeasurableSet (measure_ne_top _ _)
    filter_upwards [this] with Γ hΓ h0
    exact (hΓ.symm ▸ h0 : _)

include h hW hM hN hE in
theorem num_strip : ∀ᵐ Γ ∂S49.whole, ∀ n : ℤ, num (Ico (n : ℝ) (n + 1)) Γ ≠ ⊤ := by
  refine ae_all_iff.2 fun n => ?_
  have hm := measurable_num (measurableSet_Ico (a := (n : ℝ)) (b := n + 1))
  refine (ae_lt_top hm ?_).mono fun Γ hΓ => hΓ.ne
  have hB : MeasurableSet {x : ℝ × ChainShape | x.1 ∈ Ico (n : ℝ) (n + 1)} := measurable_fst measurableSet_Ico
  have e : ∫⁻ Γ, num (Ico (n : ℝ) (n + 1)) Γ ∂S49.whole = chainCampbell S49.whole {x | x.1 ∈ Ico (n : ℝ) (n + 1)} := by
    rw [← lintegral_indicator_one hB]
    exact (campbell_Sm S49.whole (G := fun p => (Ico (n : ℝ) (n + 1)).indicator (1 : ℝ → ℝ≥0∞) p.1)
      ((measurable_one.indicator measurableSet_Ico).comp measurable_fst)).symm
  rw [e, ← campbell_shift (all_nice hW hM hN) (whole_dil hM hN n), Measure.map_apply (by fun_prop) hB]
  convert strip_finite h hW hM hN hE using 2
  ext x
  show (n : ℝ) ≤ x.1 + n ∧ x.1 + n < n + 1 ↔ 0 ≤ x.1 ∧ x.1 < 1
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

include h hW hM hN hE in
/-- **There is a next loop.** -/
theorem drop_pos : ∀ᵐ Γ ∂S49.whole, ∀ i : Occurrence Γ, surroundsZero (occurrenceLoop i) → 0 < nextDrop Γ (occurrenceLoop i) := by
  filter_upwards [none_below hW hM hN, num_strip h hW hM hN hE] with Γ h1 h2 i hi
  set t := logRadius (occurrenceLoop i) with ht
  set S : Set ℝ := {u : ℝ | 0 < u ∧ ∃ j : Occurrence Γ, surroundsZero (occurrenceLoop j) ∧ u = t - logRadius (occurrenceLoop j)} with hS
  show 0 < sInf S
  have hne : S.Nonempty := by
    obtain ⟨q, hq⟩ := exists_rat_lt t
    obtain ⟨r, hr⟩ := exists_rat_gt t
    have h3 : num (Iio (q : ℝ)) Γ ≠ 0 := fun h0 => num_zero.1 (h1 q r h0) i hi hr
    rw [Ne, num_zero] at h3
    push Not at h3
    obtain ⟨j, hj, hj'⟩ := h3
    exact ⟨_, by linarith [mem_Iio.1 hj'], j, hj, rfl⟩
  have hfin : (S ∩ Iic 1).Finite := by
    refine (((num_finite (h2 (⌊t⌋ - 1))).union (num_finite (h2 ⌊t⌋))).image fun j => t - logRadius (occurrenceLoop j)).subset ?_
    rintro u ⟨⟨hu, j, hj, rfl⟩, hu1⟩
    refine ⟨j, ?_, rfl⟩
    have a1 := Int.floor_le t
    have a2 := Int.lt_floor_add_one t
    have a3 : t - logRadius (occurrenceLoop j) ≤ 1 := hu1
    rcases lt_or_ge (logRadius (occurrenceLoop j)) ⌊t⌋ with h5 | h5
    · exact Or.inl ⟨hj, by push_cast; linarith, by push_cast; linarith⟩
    · exact Or.inr ⟨hj, h5, by linarith⟩
  have h0 : (0 : ℝ) ∈ (S ∩ Iic 1)ᶜ := fun h' => lt_irrefl _ h'.1.1
  obtain ⟨δ, hδ, hδ'⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl 0 h0
  refine (lt_min hδ one_pos).trans_le (le_csInf hne fun u hu => ?_)
  by_contra hlt
  have hlt := not_le.1 hlt
  refine hδ' (mem_ball_zero_iff.2 ?_) ⟨hu, (hlt.trans_le (min_le_right _ _)).le⟩
  rw [Real.norm_of_nonneg hu.1.le]; exact hlt.trans_le (min_le_left _ _)

#print axioms drop_pos
end CriticalFK.P618

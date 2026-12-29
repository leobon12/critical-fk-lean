import CriticalFK.P1698Cells

/-! P1698: one index of the sequence: the finite sample is chosen in the cell of the limit, except when one uniform number is large. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P1698
open P191

variable {E F : Type} [MeasurableSpace E] [MeasurableSpace F]

theorem uniform_below {a : ℝ≥0∞} (ha : a ≤ 1) : (volume : Measure I) {u | ENNReal.ofReal u < a} = a := by
  have ht : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have h1 : (volume : Measure I) {u | ENNReal.ofReal u < a} = volume (Subtype.val '' {u : I | ENNReal.ofReal u < a}) := by
    exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply volume _
  have h2 : Subtype.val '' {u : I | ENNReal.ofReal u < a} = Ico 0 a.toReal := by
    have h3 : a.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ha)
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.2.1, (ENNReal.ofReal_lt_iff_lt_toReal u.2.1 ht).1 hu⟩
    · rintro ⟨h4, h5⟩
      exact ⟨⟨x, h4, h5.le.trans h3⟩, (ENNReal.ofReal_lt_iff_lt_toReal h4 ht).2 h5, rfl⟩
  rw [h1, h2, Real.volume_Ico, sub_zero, ENNReal.ofReal_toReal ht]

/-- **One index.** A coupling `C` with a good set `W`, and countably many cells: the finite sample and its old partner `y'` are chosen again for the
new `y`, such that the pair is in `W` and `y'` in the cell of `y`, except when the uniform number `u` is above the good fraction of the cell. -/
theorem one_index [StandardBorelSpace E] [StandardBorelSpace F] {ν : Measure F} [IsProbabilityMeasure ν] {C : Measure (E × F)} [IsProbabilityMeasure C]
    (h2 : C.map Prod.snd = ν) {W : Set (E × F)} (hW : MeasurableSet W) {c : F → ℕ} (hc : Measurable c) :
    ∃ Q : Measure ((E × F) × (F × I)), IsProbabilityMeasure Q ∧ Q.map Prod.fst = C ∧ Q.map Prod.snd = ν.prod volume ∧
      ∀ᵐ z ∂Q, ENNReal.ofReal z.2.2 < C (W ∩ {v | c v.2 = c z.2.1}) / ν {y | c y = c z.2.1} → z.1 ∈ W ∧ c z.1.2 = c z.2.1 := by
  let a : ℕ → ℝ≥0∞ := fun k => C (W ∩ {v | c v.2 = k})
  let b : ℕ → ℝ≥0∞ := fun k => ν {y | c y = k}
  have hab : ∀ k, a k ≤ b k := fun k => by
    refine (measure_mono inter_subset_right).trans ?_
    have h3 : MeasurableSet {y | c y = k} := hc (measurableSet_singleton k)
    change C (Prod.snd ⁻¹' {y | c y = k}) ≤ _
    rw [← Measure.map_apply measurable_snd h3, h2]
  have hb : ∀ k, b k ≠ ⊤ := fun k => measure_ne_top _ _
  let s : E × F → ℕ := fun v => if v ∈ W then c v.2 + 1 else 0
  let t : F × I → ℕ := fun z => if ENNReal.ofReal z.2 < a (c z.1) / b (c z.1) then c z.1 + 1 else 0
  have hs : Measurable s := Measurable.ite hW ((measurable_of_countable Nat.succ).comp (hc.comp measurable_snd)) measurable_const
  have hma : Measurable fun z : F × I => a (c z.1) / b (c z.1) := (measurable_of_countable fun k => a k / b k).comp (hc.comp measurable_fst)
  have ht : Measurable t := Measurable.ite
    (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_subtype_coe.comp measurable_snd)) hma)
    ((measurable_of_countable Nat.succ).comp (hc.comp measurable_fst)) measurable_const
  have p1 : IsProbabilityMeasure (C.map s) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure ((ν.prod volume).map t) := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).2 inferInstance
  have hsome : ∀ k, C.map s {k + 1} = (ν.prod (volume : Measure I)).map t {k + 1} := fun k => by
    rw [Measure.map_apply hs (measurableSet_singleton _), Measure.map_apply ht (measurableSet_singleton _)]
    have e1 : s ⁻¹' {k + 1} = W ∩ {v | c v.2 = k} := by
      ext v; by_cases h : v ∈ W <;> simp [s, h]
    have e2 : t ⁻¹' {k + 1} = {y | c y = k} ×ˢ {u : I | ENNReal.ofReal u < a k / b k} := by
      ext ⟨y, u⟩
      simp only [t, mem_preimage, mem_singleton_iff, mem_prod, mem_ofPred_eq]
      constructor
      · intro h
        split_ifs at h with h3
        obtain rfl := Nat.succ.inj h
        exact ⟨rfl, h3⟩
      · rintro ⟨rfl, h3⟩
        rw [ite_eq_left h3]
    rw [e1, e2, Measure.prod_prod, uniform_below (ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hab k))]
    change a k = b k * (a k / b k)
    rcases eq_or_ne (b k) 0 with h | h
    · rw [h, zero_mul]; exact le_antisymm (h ▸ hab k) zero_le
    · rw [ENNReal.mul_div_cancel h (hb k)]
  have hlaw : C.map s = (ν.prod (volume : Measure I)).map t := by
    have hr : ∀ m : Measure ℕ, IsProbabilityMeasure m → m {0} = 1 - ∑' k, m {k + 1} := fun m hm => by
      have h3 : m (range Nat.succ) = ∑' k, m {k + 1} := by
        rw [← iUnion_singleton_eq_range, measure_iUnion (fun i j hij => by simpa using hij) fun k => measurableSet_singleton _]
      have h4 : ({0} : Set ℕ) = (range Nat.succ)ᶜ := by ext o; cases o <;> simp
      rw [h4, prob_compl_eq_one_sub (MeasurableSet.of_discrete), h3]
    refine Measure.ext_of_singleton fun o => ?_
    cases o with
    | succ k => exact hsome k
    | zero => rw [hr _ p1, hr _ p2]; simp only [hsome]
  obtain ⟨Q, q1, q2, q3, q4⟩ := P908.couple_of_agree (μ := C) (ν := ν.prod (volume : Measure I)) hs ht (S := univ) (by rw [hlaw])
    (ε := 0) (by simp)
  refine ⟨Q, q1, q2, q3, ?_⟩
  have h5 : Q {z | ¬ s z.1 = t z.2} = 0 := le_antisymm (by simpa using q4) zero_le
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h5] with z h6 h7
  have h8 : s z.1 = t z.2 := not_not.1 h6
  have h9 : t z.2 = c z.2.1 + 1 := ite_eq_left h7
  rw [h9] at h8
  by_cases h : z.1 ∈ W
  · have h10 : s z.1 = c z.1.2 + 1 := ite_eq_left h
    exact ⟨h, by omega⟩
  · have h10 : s z.1 = 0 := ite_eq_right h
    omega

end CriticalFK.P1698

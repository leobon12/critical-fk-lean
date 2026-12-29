import CriticalFK.P509Words
import CriticalFK.P504
import CriticalFK.P386Domination
import CriticalFK.I01StatementsMainExperiment

/-! P509: the law of the stopped disk with its independent continuation, and its
comparison with the raw word (pp. 171-173, 181). -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CriticalFK.P509
open I01 F14 S08 S19

instance disk_law_prob (p : ℕ) : IsProbabilityMeasure (diskLaw p) := P504.disk_probability p

/-- The finite sample read from the disk, the tape and the raw word. -/
def readSample (p : ℕ) (z : (S03.Disk p × (ℕ → Bool)) × (Fin (segmentBudget p) → RawMove)) :
    FiniteBalancedSample :=
  ⟨p, (z.1.1, List.ofFn (fun i : Fin (S03.diskLoops z.1.1) => z.1.2 i)), List.ofFn z.2⟩

theorem read_measurable (p : ℕ) : Measurable (readSample p) := by
  let H : (S03.Disk p × (Fin (segmentBudget p) → RawMove)) × (ℕ → Bool) → FiniteBalancedSample :=
    fun y => readSample p ((y.1.1, y.2), y.1.2)
  have hH : Measurable H := by
    apply measurable_from_prod_countable_right
    intro y
    let r : (ℕ → Bool) → (Fin (S03.diskLoops y.1) → Bool) := fun u i => u i
    have hr : Measurable r := Measurable.of_eval fun i => measurable_pi_apply i.val
    exact (measurable_of_countable (fun b : Fin (S03.diskLoops y.1) → Bool =>
      (⟨p, (y.1, List.ofFn b), List.ofFn y.2⟩ : FiniteBalancedSample))).comp hr
  exact hH.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)

theorem law_eq (p : ℕ) : finiteBalancedLaw p =
    ((diskLaw p).prod (rawWordLaw S03.cStar S03.f S03.gTilde (segmentBudget p))).map
      (readSample p) := rfl

theorem MainProbability_of : CriticalFK.I01.MainProbability := fun p => by
  rw [law_eq]
  exact (Measure.isProbabilityMeasure_map_iff (read_measurable p).aemeasurable).2 inferInstance

/-- The finite sample has the word of the disk with the whole tape. -/
theorem read_word (p : ℕ) (z : (S03.Disk p × (ℕ → Bool)) × (Fin (segmentBudget p) → RawMove)) :
    (readSample p z).word = (balancedSegment (diskCode z.1.1 z.1.2)).word := by
  have h : diskCode z.1.1 (fun i =>
      (List.ofFn (fun i : Fin (S03.diskLoops z.1.1) => z.1.2 i))[i]?.getD false) =
      diskCode z.1.1 z.1.2 :=
    P504.code_prefix P503.DiskEncoding_of z.1.1 _ _ fun i hi => by simp [hi]
  exact congrArg (fun c => (balancedSegment c).word) h

theorem word_event (p : ℕ) (w : Word) :
    diskLaw p {x | (balancedSegment (diskCode x.1 x.2)).word = w} = wordMass p w := by
  rw [← P504.word_mass]
  refine (P504.code_event p {d | (balancedSegment d).word = w}).trans (tsum_congr fun d => ?_)
  by_cases h : (balancedSegment d).word = w <;> simp [h]

/-- If the increments are `v`, then the word is a prefix of `v` and the tail is the rest. -/
theorem increments_split {p : ℕ}
    (z : (S03.Disk p × (ℕ → Bool)) × (Fin (segmentBudget p) → RawMove))
    (v : Fin (segmentBudget p) → RawMove) (hz : ∀ i, (readSample p z).increment i.val = v i)
    (hl : (readSample p z).word.length ≤ segmentBudget p) :
    (readSample p z).word.map forgetStep <+: List.ofFn v ∧
    ∀ j : Fin (segmentBudget p), ∀ a,
      (List.ofFn v)[(readSample p z).word.length + j.val]? = some a → z.2 j = a := by
  constructor
  · rw [List.prefix_iff_getElem?]
    intro i hi
    have hi' : i < (readSample p z).word.length := by simpa using hi
    have h := hz ⟨i, by omega⟩
    simp only [FiniteBalancedSample.increment, List.getElem?_eq_getElem hi'] at h
    rw [List.getElem?_ofFn, dite_eq_left (by omega), List.getElem_map, h]
  · intro j a ha
    rw [List.getElem?_ofFn] at ha
    split_ifs at ha with hj
    have h := hz ⟨_, hj⟩
    have hn : (readSample p z).word[(readSample p z).word.length + j.val]? = none :=
      List.getElem?_eq_none (by omega)
    simp only [FiniteBalancedSample.increment, hn, Nat.add_sub_cancel_left] at h
    have h2 : (readSample p z).2.2[j.val]? = some (z.2 j) := by
      simp [readSample]
    rw [h2] at h
    exact h.trans (Option.some.inj ha)

theorem MainRawDomination_of : CriticalFK.I01.MainRawDomination := by
  obtain ⟨C, hC, p₀, h⟩ := P386.StoppedDomination_of
  refine ⟨max p₀ 1, ENNReal.ofReal C, ENNReal.ofReal_lt_top, fun p hp => ?_⟩
  have hp0 : 0 < p := by omega
  have hdom := h p (by omega)
  set n := segmentBudget p with hn
  refine Measure.le_iff'.2 ?_
  suffices hs : ∀ v : Fin n → RawMove,
      (finiteBalancedLaw p).map (fun z => fun i : Fin n => z.increment i) {v} ≤
        ENNReal.ofReal C * rawWordLaw S03.cStar S03.f S03.gTilde n {v} by
    intro A
    rw [← Measure.tsum_indicator_apply_singleton _ A MeasurableSet.of_discrete,
      ← Measure.tsum_indicator_apply_singleton _ A MeasurableSet.of_discrete]
    refine ENNReal.tsum_le_tsum fun v => indicator_le_indicator ?_
    simpa using hs v
  intro v
  have hv : rawWordLaw S03.cStar S03.f S03.gTilde n {v} = ((List.ofFn v).map mv).prod := by
    rw [rawWordLaw, Measure.pi_singleton, List.map_ofFn, List.prod_ofFn]
    exact Finset.prod_congr rfl fun i _ => P161.rawMove_singleton _
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton v), law_eq,
    Measure.map_apply (read_measurable p) MeasurableSet.of_discrete, hv]
  let T : Word → Set (Fin n → RawMove) := fun w =>
    if w.length ≤ n then
      if w.map forgetStep <+: List.ofFn v then
        {u | ∀ j : Fin n, ∀ a, (List.ofFn v)[w.length + j.val]? = some a → u j = a} else ∅
    else univ
  have hcover : (readSample p ⁻¹' ((fun z => fun i : Fin n => z.increment i) ⁻¹' {v})) ⊆
      ⋃ w : Word, {x : S03.Disk p × (ℕ → Bool) |
        (balancedSegment (diskCode x.1 x.2)).word = w} ×ˢ T w := by
    intro z hz
    have hz' : ∀ i : Fin n, (readSample p z).increment i.val = v i := fun i => congrFun hz i
    refine mem_iUnion.2 ⟨(readSample p z).word, (read_word p z).symm, ?_⟩
    simp only [T]
    split_ifs with h1 h2
    · exact (increments_split z v hz' h1).2
    · exact absurd (increments_split z v hz' h1).1 h2
    · trivial
  refine (measure_mono hcover).trans ((measure_iUnion_le _).trans ?_)
  refine le_trans ?_ (mul_le_mul_right (stopped_tail_le p (List.ofFn v) p) (ENNReal.ofReal C))
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w => ?_
  rw [Measure.prod_prod, word_event, ← mul_assoc, List.length_ofFn]
  have hw : wordMass p w ≤ ENNReal.ofReal C *
      (if IsSegmentFrom p n p w then (w.map rawAtom).prod else 0) := by
    refine (hdom w).trans (mul_le_mul_right (le_of_eq ?_) _)
    rw [rawStoppedAtom]
    exact if_congr ⟨fun h => h.2.2, fun h => ⟨hp0, segmentBudget_pos p, h⟩⟩ rfl rfl
  by_cases hs : IsSegmentFrom p n p w
  · refine mul_le_mul' hw (le_of_eq ?_)
    have hlen := segment_length p n p w hs
    simp only [T, tailMass, ite_eq_left hlen]
    split_ifs
    · exact tail_event n w.length (List.ofFn v) (by simp)
    · exact measure_empty
  · rw [ite_eq_right hs, mul_zero] at hw
    rw [le_antisymm hw zero_le, zero_mul]
    exact zero_le

end CriticalFK.P509

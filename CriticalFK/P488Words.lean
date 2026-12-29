import CriticalFK.P488Rings
import CriticalFK.S48DefsFinite
import CriticalFK.P160Peeling
import CriticalFK.P163ValidWords
import CriticalFK.P163Endpoint
import CriticalFK.P165Walk

/-! P488: thick rings are rare in the peeling: in the first `N` steps, and after the side sum was small unless it
becomes large again (first passage: the first thick ring is compared with the first long one). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P488
open F14 S08

theorem sequences : S08.L5_10b := P160.L5_10b_of recursion
theorem sequence_spec (b : SideLengths) : IsPeelingSequenceLaw b (peelingSequenceLaw b) := sequences.2.2.1 b
instance (b : SideLengths) : IsProbabilityMeasure (peelingSequenceLaw b) := (sequence_spec b).1

/-! ### The word of a sequence -/

lemma stopWord_iff {s : PeelingSequence} {w : List Step} :
    (S48.stopWord s = w ∧ ∃ n, s n = none) ↔ ∀ i ≤ w.length, s i = w[i]? := by
  constructor
  · rintro ⟨hw, h⟩
    have H : ∀ i : Fin (Nat.find h), ∃ a, s i = some a := fun i => Option.ne_none_iff_exists'.1 (Nat.find_min h i.2)
    choose a ha using H
    have e : S48.stopWord s = List.ofFn a := by
      rw [S48.stopWord, dite_eq_left h, show (fun i : Fin (Nat.find h) => s i) = some ∘ a from funext ha, ← List.map_ofFn]
      simp [List.reduceOption, List.filterMap_map]
    rw [← hw, e]
    intro i hi
    rw [List.length_ofFn] at hi
    rcases hi.eq_or_lt with rfl | hi
    · rw [List.getElem?_eq_none (by simp)]; exact Nat.find_spec h
    · rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_ofFn]; exact ha ⟨i, hi⟩
  · intro H
    have h : ∃ n, s n = none := ⟨w.length, by rw [H _ le_rfl]; simp⟩
    have hn : Nat.find h = w.length := (Nat.find_eq_iff h).2 ⟨by rw [H _ le_rfl]; simp, fun i hi => by
      rw [H i hi.le, List.getElem?_eq_getElem hi]; simp⟩
    refine ⟨?_, h⟩
    have e : (List.ofFn fun i : Fin (Nat.find h) => s i) = w.map some := by
      refine List.ext_getElem (by simp [hn]) fun i h1 h2 => ?_
      have hi : i < w.length := by simpa using h2
      rw [List.getElem_ofFn, List.getElem_map]
      simp only
      rw [H i hi.le, List.getElem?_eq_getElem hi]
    rw [S48.stopWord, dite_eq_left h, e]
    simp [List.reduceOption, List.filterMap_map]

lemma stopWord_get {s : PeelingSequence} {i : ℕ} {a : Step} (h : (S48.stopWord s)[i]? = some a) : s i = some a := by
  by_cases hn : ∃ n, s n = none
  · rw [stopWord_iff.1 ⟨rfl, hn⟩ i (List.getElem?_eq_some_iff.1 h).1.le, h]
  · rw [S48.stopWord, dite_eq_right hn] at h; simp at h

theorem measurable_stopWord : Measurable S48.stopWord := by
  have := P163.countable_step
  refine measurable_to_countable' fun w => ?_
  have e : S48.stopWord ⁻¹' {w} = (⋂ i, ⋂ _ : i ≤ w.length, {s : PeelingSequence | s i = w[i]?}) ∪
      ((⋂ n, {s : PeelingSequence | s n = none}ᶜ) ∩ {_s | w = []}) := by
    ext s
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iInter, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    by_cases h : ∃ n, s n = none
    · rw [← stopWord_iff]
      constructor
      · exact fun hw => Or.inl ⟨hw, h⟩
      · rintro (h1 | h1)
        · exact h1.1
        · exact absurd h (by simpa using h1.1)
    · rw [← stopWord_iff, S48.stopWord, dite_eq_right h]
      constructor
      · exact fun hw => Or.inr ⟨fun n hn => h ⟨n, hn⟩, hw.symm⟩
      · rintro (h1 | h1)
        · exact h1.1
        · exact h1.2.symm
  rw [e]
  have hN : ∀ n (o : Option Step), MeasurableSet {s : PeelingSequence | s n = o} := fun n o =>
    measurable_pi_apply n (measurableSet_singleton _)
  exact (MeasurableSet.iInter fun i => .iInter fun _ => hN i _).union
    ((MeasurableSet.iInter fun n => (hN n _).compl).inter (.const _))

/-- A bound for a set of words from a bound for every split. -/
theorem wordLaw_le {A : Set (SideLengths × List Step)} {r : ℝ≥0∞}
    (h : ∀ b, peelingSequenceLaw b {s | (b, S48.stopWord s) ∈ A} ≤ r) (k : ℕ) : S48.wordLaw k A ≤ r := by
  have := P163.countable_step
  have := P163.countable_lengths
  have hs : Measurable fun b : SideLengths => (peelingSequenceLaw b).map fun s => (b, S48.stopWord s) := .of_discrete
  rw [S48.wordLaw, Measure.bind_apply (.of_discrete) hs.aemeasurable]
  refine (lintegral_mono fun b => (?_ : _ ≤ r)).trans ?_
  · rw [Measure.map_apply (measurable_const.prodMk measurable_stopWord) (.of_discrete)]
    exact h b
  · rw [lintegral_const]
    refine mul_le_of_le_one_right zero_le ?_
    exact prob_le_one

/-- Side lengths before the step `i`, read from the word. -/
lemma before_take (b : SideLengths) (s : PeelingSequence) {w : List Step} {i : ℕ} (hi : i ≤ w.length)
    (h : ∀ j < i, s j = w[j]?) : beforeLengths b s i = runLengths b (w.take i) := by
  have hlen : ∀ j : Fin i, (j : ℕ) < w.length := fun j => j.2.trans_le hi
  rw [P163.before_eq_run (fun j : Fin i => w[j.1]'(hlen j)) fun j => by
    rw [h j j.2, List.getElem?_eq_getElem (hlen j)]]
  congr 1
  refine List.ext_getElem (by simp [hi]) fun j h1 h2 => ?_
  rw [List.getElem_ofFn, List.getElem_take]

theorem word_valid (k : ℕ) : ∀ᵐ q ∂S48.wordLaw k, (runLengths q.1 q.2).isSome := by
  refine ae_iff.2 (nonpos_iff_eq_zero.1 (wordLaw_le (fun b => ?_) k))
  refine (measure_mono_null ?_ (ae_iff.1 (P163.valid_cylinders sequences b))).le
  intro s hs
  simp only [mem_ofPred_eq] at hs ⊢
  intro H
  have h1 := H (S48.stopWord s).length (fun i => (S48.stopWord s)[i.1]) fun i => stopWord_get (by simp)
  rw [List.ofFn_getElem] at h1
  exact hs h1

/-! ### One step after a prefix -/

lemma mass_snoc (b : SideLengths) (w : List Step) (x : Step) :
    peelWordMass b (w ++ [x]) = match runLengths b w with
      | none => 0 | some c => peelWordMass b w * peelStepMass c x := by
  induction w generalizing b with
  | nil =>
    simp only [List.nil_append, peelWordMass, runLengths, one_mul]
    cases h : lengthStep b x with
    | none => simp [peelStepMass, h]
    | some c => simp
  | cons a w ih =>
    simp only [List.cons_append, peelWordMass, runLengths]
    cases h : lengthStep b a with
    | none => simp
    | some c =>
      simp only [Option.bind_some, ih]
      cases runLengths c w with
      | none => simp
      | some d => simp only; ring

/-- The prefix `a`, then a step of the set `S`. -/
lemma snoc_law (b : SideLengths) {i : ℕ} (a : Fin i → Step) (S : Step → Prop) :
    peelingSequenceLaw b {s | (∀ j : Fin i, s j = some (a j)) ∧ ∃ x, s i = some x ∧ S x} =
      match runLengths b (List.ofFn a) with
      | none => 0 | some c => peelWordMass b (List.ofFn a) * ∑' x, if S x then peelStepMass c x else 0 := by
  have := P163.countable_step
  have e : {s : PeelingSequence | (∀ j : Fin i, s j = some (a j)) ∧ ∃ x, s i = some x ∧ S x} =
      ⋃ x : Step, {s | (∀ j : Fin i, s j = some (a j)) ∧ s i = some x ∧ S x} := by ext; simp
  have hN : ∀ n (o : Option Step), MeasurableSet {s : PeelingSequence | s n = o} := fun n o =>
    measurable_pi_apply n (measurableSet_singleton _)
  have h1 : ∀ x, peelingSequenceLaw b {s | (∀ j : Fin i, s j = some (a j)) ∧ s i = some x ∧ S x} =
      if S x then peelWordMass b (List.ofFn a ++ [x]) else 0 := by
    intro x
    split_ifs with h
    · have h2 := (sequence_spec b).2.2 (i + 1) (Fin.snoc a x : Fin (i + 1) → Step)
      rw [List.ofFn_succ_last] at h2
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at h2
      rw [← h2]
      congr 1; ext s
      simp only [mem_ofPred_eq, h, and_true]
      constructor
      · rintro ⟨h3, h4⟩ j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simpa using h4
        · simpa using h3 j
      · intro h3
        exact ⟨fun j => by simpa using h3 j.castSucc, by simpa using h3 (Fin.last i)⟩
    · simp [h]
  rw [e, measure_iUnion]
  · simp_rw [h1, mass_snoc]
    cases runLengths b (List.ofFn a) with
    | none => simp
    | some c =>
      simp only
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun x => by split_ifs <;> simp
  · intro x y hxy
    refine Set.disjoint_left.2 fun s h2 h3 => hxy ?_
    exact Option.some.inj (h2.2.1.symm.trans h3.2.1)
  · intro x
    have e2 : {s : PeelingSequence | (∀ j : Fin i, s j = some (a j)) ∧ s i = some x ∧ S x} =
        (⋂ j : Fin i, {s | s j = some (a j)}) ∩ ({s | s i = some x} ∩ {_s | S x}) := by ext; simp
    rw [e2]
    exact (MeasurableSet.iInter fun j => hN _ _).inter ((hN _ _).inter (.const _))

/-- **Comparison of one step.** `G` depends on the steps before `i` only. -/
theorem step_compare {S S' : Step → Prop} {ρ : ℝ≥0∞}
    (h : ∀ c, (∑' x, if S x then peelStepMass c x else 0) ≤ ρ * ∑' x, if S' x then peelStepMass c x else 0)
    (b : SideLengths) (i : ℕ) {G : Set PeelingSequence}
    (hG : ∀ s s' : PeelingSequence, (∀ j < i, s j = s' j) → s ∈ G → s' ∈ G) :
    peelingSequenceLaw b {s | s ∈ G ∧ ∃ x, s i = some x ∧ S x} ≤
      ρ * peelingSequenceLaw b {s | s ∈ G ∧ ∃ x, s i = some x ∧ S' x} := by
  have := P163.countable_step
  let P : (Fin i → Step) → Prop := fun a => ∃ s ∈ G, ∀ j : Fin i, s j = some (a j)
  have hN : ∀ n (o : Option Step), MeasurableSet {s : PeelingSequence | s n = o} := fun n o =>
    measurable_pi_apply n (measurableSet_singleton _)
  have cyl : ∀ (T : Step → Prop) (a : Fin i → Step),
      MeasurableSet {s : PeelingSequence | P a ∧ (∀ j : Fin i, s j = some (a j)) ∧ ∃ x, s i = some x ∧ T x} := by
    intro T a
    have e2 : {s : PeelingSequence | P a ∧ (∀ j : Fin i, s j = some (a j)) ∧ ∃ x, s i = some x ∧ T x} =
        {_s | P a} ∩ ((⋂ j : Fin i, {s | s j = some (a j)}) ∩ ⋃ x : Step, ({s | s i = some x} ∩ {_s | T x})) := by
      ext; simp
    rw [e2]
    exact (MeasurableSet.const _).inter ((MeasurableSet.iInter fun j => hN _ _).inter
      (.iUnion fun x => (hN _ _).inter (.const _)))
  have key : ∀ T : Step → Prop, peelingSequenceLaw b {s | s ∈ G ∧ ∃ x, s i = some x ∧ T x} =
      ∑' a : Fin i → Step, if P a then
        peelingSequenceLaw b {s | (∀ j : Fin i, s j = some (a j)) ∧ ∃ x, s i = some x ∧ T x} else 0 := by
    intro T
    have e : ({s | s ∈ G ∧ ∃ x, s i = some x ∧ T x} : Set PeelingSequence) =ᵐ[peelingSequenceLaw b]
        ⋃ a : Fin i → Step, {s | P a ∧ (∀ j : Fin i, s j = some (a j)) ∧ ∃ x, s i = some x ∧ T x} := by
      filter_upwards [(sequence_spec b).2.1] with s hs
      refine propext ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨h1, x, h2, h3⟩ := hx
        have H : ∀ j : Fin i, ∃ a, s j = some a := fun j => Option.ne_none_iff_exists'.1 fun h4 => by
          rw [hs j i j.2.le h4] at h2; cases h2
        choose a ha using H
        exact mem_iUnion.2 ⟨a, ⟨s, h1, ha⟩, ha, x, h2, h3⟩
      · obtain ⟨a, ⟨s', h1, h2⟩, h3, h4⟩ := mem_iUnion.1 hx
        exact ⟨hG s' s (fun j hj => (h2 ⟨j, hj⟩).trans (h3 ⟨j, hj⟩).symm) h1, h4⟩
    rw [measure_congr e, measure_iUnion]
    · refine tsum_congr fun a => ?_
      by_cases ha : P a <;> simp [ha]
    · intro a a' haa
      refine Set.disjoint_left.2 fun s h2 h3 => haa (funext fun j => ?_)
      exact Option.some.inj ((h2.2.1 j).symm.trans (h3.2.1 j))
    · exact cyl T
  rw [key, key, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => ?_
  split_ifs with ha
  · rw [snoc_law, snoc_law]
    cases runLengths b (List.ofFn a) with
    | none => simp
    | some c =>
      simp only
      rw [mul_left_comm]
      exact mul_le_mul_right (h c) _
  · simp

end CriticalFK.P488
#print axioms CriticalFK.P488.step_compare

import CriticalFK.P483Square
import CriticalFK.S48DefsFinite
import CriticalFK.P163Endpoint
import CriticalFK.P163Projective
import CriticalFK.P160Peeling

/-! P483: words as they are read from the sequence of steps: `stopWord` is measurable and loses nothing,
since the peeling stops almost surely; sums over first passage words. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P483
open F14 S08

theorem sequence_spec (b : SideLengths) : IsPeelingSequenceLaw b (peelingSequenceLaw b) :=
  (P160.L5_10b_of recursion).2.2.1 b

/-! ### The word of a sequence -/

/-- The word is the list of the steps before the first missing one. -/
lemma stopWord_eq {s : PeelingSequence} (h : ∃ n, s n = none) :
    ∃ a : Fin (Nat.find h) → Step, (∀ i : Fin (Nat.find h), s i = some (a i)) ∧ S48.stopWord s = List.ofFn a := by
  have H : ∀ i : Fin (Nat.find h), ∃ a, s i = some a := fun i =>
    Option.ne_none_iff_exists'.1 (Nat.find_min h i.2)
  choose a ha using H
  refine ⟨a, ha, ?_⟩
  rw [S48.stopWord, dite_eq_left h]
  have e : (fun i : Fin (Nat.find h) => s i) = some ∘ a := funext ha
  rw [e, ← List.map_ofFn]
  simp [List.reduceOption, List.filterMap_map]

lemma stopWord_none {s : PeelingSequence} (h : ¬ ∃ n, s n = none) : S48.stopWord s = [] := by
  rw [S48.stopWord, dite_eq_right h]

lemma stopWord_get {s : PeelingSequence} {i : ℕ} {a : Step} (h : (S48.stopWord s)[i]? = some a) : s i = some a := by
  by_cases hn : ∃ n, s n = none
  · obtain ⟨c, hc, he⟩ := stopWord_eq hn
    rw [he] at h
    obtain ⟨hi, h1⟩ := List.getElem?_eq_some_iff.1 h
    rw [List.length_ofFn] at hi
    have := hc ⟨i, hi⟩
    rw [List.getElem_ofFn] at h1
    rw [← h1]; exact this
  · rw [stopWord_none hn] at h; simp at h

/-- Nothing is lost if the sequence stops. -/
lemma sequence_stopWord {s : PeelingSequence} (h : ∃ n, s n = none)
    (ha : ∀ i j : ℕ, i ≤ j → s i = none → s j = none) : S48.asSequence (S48.stopWord s) = s := by
  obtain ⟨c, hc, he⟩ := stopWord_eq h
  funext i
  rw [S48.asSequence, he]
  by_cases hi : i < Nat.find h
  · rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_ofFn]
    exact (hc ⟨i, hi⟩).symm
  · rw [List.getElem?_eq_none (by simpa using hi)]
    exact (ha _ _ (not_lt.1 hi) (Nat.find_spec h)).symm

theorem measurable_stopWord : Measurable S48.stopWord := by
  have := P163.countable_step
  refine measurable_to_countable' fun w => ?_
  let F : ℕ → PeelingSequence → List Step := fun n s => (List.ofFn fun i : Fin n => s i).reduceOption
  have hF : ∀ n, Measurable (F n) := fun n =>
    (Measurable.of_discrete (f := fun d : Fin n → Option Step => (List.ofFn d).reduceOption)).comp
      (Measurable.of_eval fun i => measurable_pi_apply _)
  have hN : ∀ n, MeasurableSet {s : PeelingSequence | s n = none} := fun n =>
    measurable_pi_apply n (measurableSet_singleton _)
  have e : S48.stopWord ⁻¹' {w} =
      (⋃ n, ({s | s n = none} ∩ ⋂ i < n, {s | s i = none}ᶜ) ∩ F n ⁻¹' {w}) ∪
        ((⋂ n, {s : PeelingSequence | s n = none}ᶜ) ∩ {_s | w = []}) := by
    ext s
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff,
      mem_ofPred_eq]
    by_cases h : ∃ n, s n = none
    · constructor
      · intro hw
        refine Or.inl ⟨Nat.find h, ⟨Nat.find_spec h, fun i hi => Nat.find_min h hi⟩, ?_⟩
        rw [← hw, S48.stopWord, dite_eq_left h]
      · rintro (⟨n, ⟨h1, h2⟩, h3⟩ | ⟨h1, -⟩)
        · have hn : Nat.find h = n := (Nat.find_eq_iff h).2 ⟨h1, fun i hi => h2 i hi⟩
          rw [S48.stopWord, dite_eq_left h, hn]; exact h3
        · exact absurd h (by simpa using h1)
    · rw [stopWord_none h]
      constructor
      · intro hw
        exact Or.inr ⟨fun n hn => h ⟨n, hn⟩, hw.symm⟩
      · rintro (⟨n, ⟨h1, -⟩, -⟩ | ⟨-, h1⟩)
        · exact absurd ⟨n, h1⟩ h
        · exact h1.symm
  rw [e]
  refine (MeasurableSet.iUnion fun n => ((hN n).inter (.iInter fun i => .iInter fun _ => (hN i).compl)).inter
    (hF n (measurableSet_singleton w))).union ((MeasurableSet.iInter fun n => (hN n).compl).inter (.const _))

/-! ### Sums over words -/

lemma mass_cons (b : SideLengths) (a : Step) (w : List Step) :
    peelWordMass b (a :: w) = match lengthStep b a with | none => 0 | some c => peelStepMass b a * peelWordMass c w :=
  rfl

/-- A bound for a set of words from a bound for one step. -/
theorem words_le {P : SideLengths → List Step → Prop} {B : SideLengths → ℝ≥0∞}
    (H : ∀ c, (∑' w, if P c w then peelWordMass c w else 0) ≤ B c ∨
      ((P c [] → 1 ≤ B c ∧ ∀ a w, ¬ P c (a :: w)) ∧ (¬ P c [] → next c B ≤ B c) ∧
        ∀ a w, P c (a :: w) → ∃ c', lengthStep c a = some c' ∧ P c' w)) (c : SideLengths) :
    (∑' w, if P c w then peelWordMass c w else 0) ≤ B c := by
  have key : ∀ n c, (∑' w : List Step, if w.length < n ∧ P c w then peelWordMass c w else 0) ≤ B c := by
    intro n
    induction n with
    | zero => intro c; simp
    | succ n ih =>
      intro c
      rcases H c with h | ⟨h1, h2, h3⟩
      · refine le_trans (ENNReal.tsum_le_tsum fun w => ?_) h
        split_ifs <;> simp_all
      · by_cases h0 : P c []
        · obtain ⟨h4, h5⟩ := h1 h0
          rw [tsum_eq_single []]
          · rw [ite_eq_left ⟨by simp, h0⟩]; exact h4
          · intro w hw
            cases w with
            | nil => exact absurd rfl hw
            | cons a w => exact ite_eq_right fun h => h5 a w h.2
        · refine le_trans ?_ (h2 h0)
          rw [P161.tsum_list_cons _ (ite_eq_right fun h => h0 h.2)]
          refine ENNReal.tsum_le_tsum fun a => ?_
          cases hs : lengthStep c a with
          | none =>
            simp only [nonpos_iff_eq_zero, ENNReal.tsum_eq_zero]
            intro w
            refine ite_eq_right fun h => ?_
            obtain ⟨c', h6, -⟩ := h3 a w h.2
            rw [hs] at h6; cases h6
          | some c' =>
            simp only
            refine le_trans ?_ (mul_le_mul_right (ih c') _)
            rw [← ENNReal.tsum_mul_left]
            refine ENNReal.tsum_le_tsum fun w => ?_
            by_cases h : (a :: w).length < n + 1 ∧ P c (a :: w)
            · obtain ⟨d, h6, h7⟩ := h3 a w h.2
              rw [hs, Option.some.injEq] at h6; subst h6
              rw [ite_eq_left h, ite_eq_left ⟨by simpa using h.1, h7⟩, mass_cons, hs]
            · rw [ite_eq_right h]; exact zero_le
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  refine le_trans ?_ (key (s.sup List.length + 1) c)
  refine le_trans (Finset.sum_le_sum fun w hw => ?_) (ENNReal.sum_le_tsum s)
  by_cases h : P c w
  · rw [ite_eq_left h, ite_eq_left ⟨Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hw), h⟩]
  · rw [ite_eq_right h]; exact zero_le

/-- The sequences which begin with a word of the set. -/
theorem prefix_le (b : SideLengths) (P : List Step → Prop) :
    peelingSequenceLaw b {s | ∃ w, P w ∧ ∀ i a, w[i]? = some a → s i = some a} ≤
      ∑' w, if P w then peelWordMass b w else 0 := by
  have := P163.countable_step
  have e : {s : PeelingSequence | ∃ w, P w ∧ ∀ i a, w[i]? = some a → s i = some a} =
      ⋃ w : List Step, {s | P w ∧ ∀ i a, w[i]? = some a → s i = some a} := by ext; simp
  rw [e]
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun w => ?_)
  by_cases h : P w
  · rw [ite_eq_left h]
    have h1 := (sequence_spec b).2.2 w.length w.get
    rw [List.ofFn_get] at h1
    rw [← h1]
    refine measure_mono fun s hs i => hs.2 i _ ?_
    rw [List.getElem?_eq_getElem i.2]; rfl
  · simp [h]

/-! ### Termination -/

/-- The mean number of steps is finite. -/
theorem steps_le {W : SideLengths → ℝ≥0∞} (hW : ∀ b, 1 + next b W ≤ W b) (n : ℕ) (b : SideLengths) :
    (∑ m ∈ Finset.range n, ∑' w : List Step, if w.length = m then peelWordMass b w else 0) ≤ W b := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    refine le_trans ?_ (hW b)
    rw [add_comm]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [tsum_eq_single []]
      · simp [peelWordMass]
      · intro w hw; rw [ite_eq_right]; simpa using hw
    · have h : ∀ m, (∑' w : List Step, if w.length = m + 1 then peelWordMass b w else 0) =
          next b fun c => ∑' w : List Step, if w.length = m then peelWordMass c w else 0 := by
        intro m
        rw [P161.tsum_list_cons _ (by simp)]
        refine tsum_congr fun a => ?_
        cases hs : lengthStep b a with
        | none => simp [mass_cons, hs]
        | some c =>
          simp only
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun w => ?_
          by_cases hw : w.length = m <;> simp [mass_cons, hs, hw]
      simp_rw [h]
      refine le_trans (le_of_eq ?_) (next_mono ih)
      unfold next
      rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      refine tsum_congr fun a => ?_
      cases lengthStep b a with
      | none => simp
      | some c => simp only; rw [Finset.mul_sum]

/-- **The peeling stops.** -/
theorem stops (b : SideLengths) : ∀ᵐ s ∂peelingSequenceLaw b, ∃ n, s n = none := by
  obtain ⟨W, hf, hW⟩ := exists_clock
  set x := peelingSequenceLaw b {s | ¬ ∃ n, s n = none} with hx
  have h1 : ∀ m : ℕ, x ≤ ∑' w : List Step, if w.length = m then peelWordMass b w else 0 := by
    intro m
    refine le_trans (measure_mono fun s hs => ?_) ((prefix_le b fun w => w.length = m).trans
      (ENNReal.tsum_le_tsum fun w => by by_cases hw : w.length = m <;> simp [hw]))
    have H : ∀ i, ∃ a, s i = some a := fun i => Option.ne_none_iff_exists'.1 fun h => hs ⟨i, h⟩
    choose a ha using H
    refine ⟨List.ofFn fun i : Fin m => a i, by simp, fun i c hc => ?_⟩
    obtain ⟨hi, h1⟩ := List.getElem?_eq_some_iff.1 hc
    rw [List.getElem_ofFn] at h1
    rw [← h1]; exact ha i
  have h2 : ∀ n : ℕ, (n : ℝ≥0∞) * x ≤ W b := fun n => by
    refine le_trans ?_ (steps_le hW n b)
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun m _ => h1 m)
    simp
  have h3 : x = 0 := by
    by_contra h0
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt h0 (hf b)
    exact absurd (h2 n) (not_le.2 hn)
  exact h3

/-- The word carries the whole sequence, almost surely. -/
theorem sequence_word (b : SideLengths) :
    ∀ᵐ s ∂peelingSequenceLaw b, S48.asSequence (S48.stopWord s) = s := by
  filter_upwards [stops b, (sequence_spec b).2.1] with s h1 h2
  exact sequence_stopWord h1 h2

end CriticalFK.P483

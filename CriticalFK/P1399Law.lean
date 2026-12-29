import CriticalFK.P574Facts
import CriticalFK.P574Child
import CriticalFK.P509Laws

/-! P1399: the steps of the main segment with their complete fillings, compared with
independent marked contents, and disintegrated over the word of raw moves. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P1399
open I01 F14 S08 S19

/-- A step with its complete filling. -/
abbrev Cell := Step × Filling
abbrev cellLaw : Measure Cell := S20.markedContentLaw
def rawOf (x : Cell) : RawMove := forgetStep x.1
def raws (l : List Cell) : List RawMove := l.map rawOf

theorem cell_atom (x : Cell) : cellLaw {x} =
    rawAtom x.1 * S03.criticalDisk x.1.child {D | (⟨x.1.child, D⟩ : Filling) = x.2} := by
  rw [cellLaw, S20.markedContentLaw, Measure.sum_apply _ (measurableSet_singleton x),
    tsum_eq_single x.1]
  · rw [Measure.smul_apply, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton x),
      smul_eq_mul]
    congr 2
    ext D
    simp [Prod.ext_iff]
  · intro a ha
    rw [Measure.smul_apply, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton x)]
    have : (fun D => (a, (⟨a.child, D⟩ : S20.DiskPayload))) ⁻¹' {x} = ∅ := by
      ext D
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      exact fun h => ha (congrArg Prod.fst h)
    rw [this, measure_empty, smul_zero]

/-! ### The word with the decoded fillings -/

theorem steps_eq (c : DiskCode) (hw : c.WellFormed) :
    (balancedTrace c).steps =
      (balancedSegment c).word.zip (P504.entries (decodedFillings (balancedSegment c).fillings)) := by
  have hf : ∀ d ∈ (balancedSegment c).fillings, d.WellFormed :=
    run_segment_fillings c.perimeter (segmentBudget c.perimeter) c hw
  have h1 : List.Forall₂ Represents (balancedSegment c).fillings
      ((balancedSegment c).fillings.map fun d => (decodedDisk d).getD pointFilling) := by
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro d hd
    have hx : ∃ D, Represents d D := P503.represents_exists d (hf d hd)
    rw [decodedDisk, dite_eq_left hx]
    exact hx.choose_spec
  exact congrArg _ (P504.forall_unique h1 (P504.decoded_spec _ hf))

theorem children_get : ∀ (w : Word) (p : ℕ), (children p w).length = w.length + 1 ∧
    ∀ i (hi : i < w.length), (children p w)[i]? = some (w[i]).child
  | [], _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | a :: w, p => by
    obtain ⟨h1, h2⟩ := children_get w (a.next p)
    refine ⟨by simp [children, h1], fun i hi => ?_⟩
    cases i with
    | zero => simp [children]
    | succ i => simpa [children] using h2 i (by simpa using hi)

theorem prod_range (l : List Cell) (f : Cell → ℝ≥0∞) :
    (l.map f).prod = ∏ i ∈ Finset.range l.length, (l[i]?.map f).getD 1 := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons, Finset.prod_range_succ']; simp [ih, mul_comm]

theorem fresh_steps (p : ℕ) (l : List Cell) :
    freshFillingState (children p (l.map Prod.fst))
      {F | (l.map Prod.fst).zip (P504.entries F) = l} * ((l.map Prod.fst).map rawAtom).prod ≤
      (l.map fun x => cellLaw {x}).prod := by
  set w := l.map Prod.fst with hw
  set qs := children p w with hqs
  obtain ⟨hlen, hget⟩ := children_get w p
  have hwl : w.length = l.length := by simp [hw]
  let S : (i : Fin qs.length) → Set (S03.Disk qs[i]) := fun i =>
    {D | ∀ hi : i.val < l.length, (⟨qs[i], D⟩ : Filling) = (l[i.val]).2}
  let φ : ℕ → ℝ≥0∞ := fun i => if h : i < qs.length then
    S03.criticalDisk qs[i] (S ⟨i, h⟩) else 1
  have hprob : ∀ q, IsProbabilityMeasure (S03.criticalDisk q) := P397.disk_probability
  have h1 : freshFillingState qs {F | w.zip (P504.entries F) = l} ≤ ∏ i ∈ Finset.range l.length, φ i := by
    rw [freshFillingState, Measure.map_apply (measurable_of_countable _) .of_discrete, freshFillings]
    refine (measure_mono (t := univ.pi S) ?_).trans ?_
    · intro d hd i _ hi
      have hd' : w.zip (P504.entries ⟨qs, d⟩) = l := hd
      have h2 := congrArg (fun m : List Cell => m[i.val]?) hd'
      simp only [List.getElem?_eq_getElem hi] at h2
      rw [List.getElem?_zip_eq_some] at h2
      have h3 := h2.2
      simp only [P504.entries, List.getElem?_ofFn] at h3
      rw [dite_eq_left i.isLt] at h3
      exact Option.some.inj h3
    · rw [Measure.pi_pi]
      have h2 : ∏ i : Fin qs.length, S03.criticalDisk qs[i] (S i) = ∏ i ∈ Finset.range qs.length, φ i := by
        rw [← Fin.prod_univ_eq_prod_range φ qs.length]
        exact Finset.prod_congr rfl fun i _ => by simp [φ]
      rw [h2, hqs, hlen, hwl, Finset.prod_range_succ]
      refine mul_le_of_le_one_right' ?_
      simp only [φ]
      split_ifs
      · exact prob_le_one
      · exact le_rfl
  refine (mul_le_mul_left h1 _).trans (le_of_eq ?_)
  have h3 : (w.map rawAtom).prod = ∏ i ∈ Finset.range l.length, (l[i]?.map fun x => rawAtom x.1).getD 1 := by
    rw [hw, List.map_map]; exact prod_range l _
  have h4 := prod_range l fun x => cellLaw {x}
  rw [h3, h4, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' : i < l.length := Finset.mem_range.1 hi
  have hiq : i < qs.length := by rw [hlen]; omega
  have hq : qs[i] = (l[i]).1.child := by
    have h := hget i (by omega)
    rw [← hqs, List.getElem?_eq_getElem hiq] at h
    simpa [hw] using Option.some.inj h
  simp only [φ, dite_eq_left hiq, List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some]
  rw [cell_atom, mul_comm]
  congr 1
  have hS : S ⟨i, hiq⟩ = {D | (⟨qs[i], D⟩ : Filling) = (l[i]).2} := by
    ext D; exact ⟨fun h => h hi', fun h _ => h⟩
  rw [hS]
  generalize (l[i]).2 = F
  revert hq
  generalize (l[i]).1.child = q
  generalize qs[i] = q'
  rintro rfl
  rfl

/-- The raw stopped mass of a list of contents. -/
def contentMass (p : ℕ) (l : List Cell) : ℝ≥0∞ :=
  if IsSegmentFrom p (segmentBudget p) p (l.map Prod.fst) then (l.map fun x => cellLaw {x}).prod else 0

theorem code_wf {p : ℕ} (x : S03.Disk p × (ℕ → Bool)) : (diskCode x.1 x.2).WellFormed :=
  (P503.DiskEncoding_of.1 p x.1 x.2).1

theorem steps_atom : ∃ (C : ℝ≥0∞) (p₀ : ℕ), C < ∞ ∧ ∀ p ≥ p₀, ∀ l : List Cell,
    finiteBalancedLaw p {z | (balancedTrace z.code).steps = l} ≤ C * contentMass p l := by
  obtain ⟨C, hC, p₀, hdom⟩ := P386.StoppedDomination_of
  refine ⟨ENNReal.ofReal C, max p₀ 1, ENNReal.ofReal_lt_top, fun p hp l => ?_⟩
  have hp0 : 0 < p := by omega
  set w := l.map Prod.fst with hw
  set A : Set FillingState := {F | w.zip (P504.entries F) = l} with hA
  have hread : ∀ z : (S03.Disk p × (ℕ → Bool)) × (Fin (segmentBudget p) → RawMove),
      (P509.readSample p z).code = diskCode z.1.1 z.1.2 := fun z =>
    P504.code_prefix P503.DiskEncoding_of z.1.1 _ _ fun i hi => by
      simp [P509.readSample, FiniteBalancedSample.disk, hi]
  have h1 : finiteBalancedLaw p {z | (balancedTrace z.code).steps = l} ≤
      diskLaw p {x | (balancedSegment ((diskRealization p).code x)).word = w ∧
        (diskRealization p).fillings x ∈ A} := by
    rw [P509.law_eq, Measure.map_apply (P509.read_measurable p) .of_discrete]
    refine (measure_mono (t := {x : S03.Disk p × (ℕ → Bool) |
      (balancedSegment ((diskRealization p).code x)).word = w ∧
        (diskRealization p).fillings x ∈ A} ×ˢ univ) fun z hz => ⟨?_, trivial⟩).trans ?_
    · have hz' : (balancedTrace (diskCode z.1.1 z.1.2)).steps = l := by
        rw [← hread z]; exact hz
      have hword : (balancedSegment (diskCode z.1.1 z.1.2)).word = w := by
        rw [← P574.trace_word, hz']
      refine ⟨hword, ?_⟩
      change w.zip (P504.entries (decodedFillings _)) = l
      rw [← hword, ← hz']
      exact (steps_eq _ (code_wf z.1)).symm
    · rw [Measure.prod_prod, measure_univ, mul_one]
  refine h1.trans ?_
  have h2 := P504.StoppedFreshness_of.2.2 p hp0 w A .of_discrete
  change diskLaw p _ = _ at h2
  rw [h2]
  refine (mul_le_mul_left (hdom p (by omega) w) _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [rawStoppedAtom, contentMass]
  by_cases hs : IsSegmentFrom p (segmentBudget p) p w
  · rw [ite_eq_left ⟨hp0, segmentBudget_pos p, hs⟩, ite_eq_left hs, mul_comm]
    exact fresh_steps p l
  · rw [ite_eq_right (fun h => hs h.2.2), zero_mul]; exact zero_le

theorem steps_le : ∃ (C : ℝ≥0∞) (p₀ : ℕ), C < ∞ ∧ ∀ p ≥ p₀, ∀ Φ : List Cell → ℝ≥0∞,
    ∫⁻ z, Φ (balancedTrace z.code).steps ∂finiteBalancedLaw p ≤
      C * ∑' l, contentMass p l * Φ l := by
  obtain ⟨C, p₀, hC, h⟩ := steps_atom
  refine ⟨C, p₀, hC, fun p hp Φ => ?_⟩
  let _ : MeasurableSpace (List Cell) := ⊤
  have : DiscreteMeasurableSpace (List Cell) := ⟨fun _ => trivial⟩
  have hm : Measurable fun z : FiniteBalancedSample => (balancedTrace z.code).steps :=
    measurable_of_countable _
  rw [← lintegral_map (f := Φ) (measurable_of_countable _) hm, lintegral_countable',
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun l => ?_
  rw [Measure.map_apply hm (measurableSet_singleton l), mul_comm, ← mul_assoc]
  exact mul_le_mul_left (h p hp l) _

/-! ### Summing over the raw words -/

theorem word_raw_sum : ∀ v : List RawMove,
    (∑' w : Word, if w.map forgetStep = v then (w.map rawAtom).prod else 0) = (v.map P509.mv).prod := by
  intro v
  induction v with
  | nil =>
    rw [tsum_eq_single []]
    · simp
    · intro w hw; simp [hw]
  | cons a v ih =>
    rw [P509.word_split]
    simp only [List.map_nil, List.map_cons, List.cons.injEq, List.prod_cons]
    rw [ite_eq_right (by simp), zero_add, ← P509.marks_sum, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun b => ?_
    by_cases hb : forgetStep b = a
    · simp only [hb, true_and, ite_true]
      rw [← ih, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun w => by split_ifs <;> simp
    · simp [hb]

theorem segment_sum (p : ℕ) : ∀ t s,
    (∑' w : Word, if IsSegmentFrom p t s w then (w.map rawAtom).prod else 0) ≤ 1 := by
  intro t
  induction t with
  | zero =>
    intro s
    rw [tsum_eq_single []]
    · simp [IsSegmentFrom]
    · intro w hw; simp [IsSegmentFrom, hw]
  | succ t ih =>
    intro s
    rw [P509.word_split]
    by_cases hb : InBand p s
    · rw [ite_eq_right (by simp [IsSegmentFrom, hb]), zero_add]
      refine le_trans (ENNReal.tsum_le_tsum fun a => ?_) P397.markedMass_sum.le
      calc _ ≤ ∑' w : Word, rawAtom a *
            (if IsSegmentFrom p t (a.next s) w then (w.map rawAtom).prod else 0) := by
            refine ENNReal.tsum_le_tsum fun w => ?_
            by_cases hw : IsSegmentFrom p t (a.next s) w
            · rw [ite_eq_left hw]; split_ifs <;> simp
            · rw [ite_eq_right (fun h => hw h.2.2)]; exact zero_le
        _ ≤ rawAtom a := by
            rw [ENNReal.tsum_mul_left]; exact mul_le_of_le_one_right' (ih _)
    · have : ∀ a (w : Word), ¬ IsSegmentFrom p (t+1) s (a :: w) := fun a w h => hb h.1
      simp only [this, ite_false, tsum_zero, add_zero]
      split_ifs <;> simp

/-- Among words of positive mass the stopping rule reads the raw moves only. -/
theorem segment_congr (p : ℕ) : ∀ (t s : ℕ) (w w' : Word), w.map forgetStep = w'.map forgetStep →
    (w.map rawAtom).prod ≠ 0 → (w'.map rawAtom).prod ≠ 0 →
    IsSegmentFrom p t s w → IsSegmentFrom p t s w' := by
  intro t
  induction t with
  | zero =>
    intro s w w' h _ _ hw
    have hw' : w = [] := hw
    subst hw'
    exact List.map_eq_nil_iff.1 h.symm
  | succ t ih =>
    intro s w w' h h0 h0' hw
    cases w with
    | nil => rw [List.map_nil] at h; rw [List.map_eq_nil_iff.1 h.symm]; exact hw
    | cons a w =>
      cases w' with
      | nil => simp at h
      | cons b w' =>
        simp only [List.map_cons, List.cons.injEq, List.prod_cons] at h h0 h0'
        have hn : ∀ side, a ≠ .face side [] ∧ b ≠ .face side [] := fun side => by
          constructor <;> rintro rfl
          · simp [rawAtom, markedWeight] at h0
          · simp [rawAtom, markedWeight] at h0'
        have key : b.Valid s ∧ a.next s = b.next s := by
          have h1 := h.1
          have hv := hw.2.1
          simp only [forgetStep, Prod.mk.injEq] at h1
          obtain ⟨h1, h2⟩ := h1
          cases a with
          | bridge x j =>
            cases b with
            | bridge y k =>
              simp only [Step.side, Step.increment] at h1 h2
              obtain rfl := h1
              obtain rfl : j = k := by omega
              exact ⟨hv, rfl⟩
            | face y r =>
              simp only [Step.increment] at h2
              have : r ≠ [] := fun hr => (hn y).2 (by rw [hr])
              have := List.length_pos_iff.2 this
              omega
          | face x r =>
            have hr : r ≠ [] := fun hr => (hn x).1 (by rw [hr])
            have := List.length_pos_iff.2 hr
            cases b with
            | bridge y k => simp only [Step.increment] at h2; omega
            | face y r' =>
              simp only [Step.increment] at h2
              have hl : r.length = r'.length := by omega
              simp only [Step.Valid, Step.next] at hv ⊢
              rw [← hl]; exact ⟨hv, rfl⟩
        refine ⟨hw.1, key.1, key.2 ▸ ih _ w w' h.2 (right_ne_zero_of_mul h0)
          (right_ne_zero_of_mul h0') hw.2.2⟩

theorem cells_prod_le (l : List Cell) :
    (l.map fun x => cellLaw {x}).prod ≤ ((l.map Prod.fst).map rawAtom).prod := by
  rw [List.map_map]
  refine List.prod_le_prod fun x _ => ?_
  rw [cell_atom]
  have := P397.disk_probability x.1.child
  exact mul_le_of_le_one_right' prob_le_one

/-- It suffices to bound the conditional sums over each word of raw moves. -/
theorem raws_le (p : ℕ) (Φ : List Cell → ℝ≥0∞) (M : ℝ≥0∞)
    (h : ∀ v : List RawMove, (∑' l, if raws l = v then (l.map fun x => cellLaw {x}).prod * Φ l else 0) ≤
      M * (v.map P509.mv).prod) :
    ∑' l, contentMass p l * Φ l ≤ M := by
  let n := segmentBudget p
  let Good : List RawMove → Prop := fun v => ∃ w : Word, w.map forgetStep = v ∧
    (w.map rawAtom).prod ≠ 0 ∧ IsSegmentFrom p n p w
  have h1 : ∑' l, contentMass p l * Φ l = ∑' v, ∑' l, if raws l = v then contentMass p l * Φ l else 0 := by
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun l => ?_
    rw [tsum_eq_single (raws l) (fun v hv => ite_eq_right hv.symm), ite_eq_left rfl]
  have h2 : ∀ v, (∑' l, if raws l = v then contentMass p l * Φ l else 0) ≤
      M * ∑' w : Word, if w.map forgetStep = v then
        (if IsSegmentFrom p n p w then (w.map rawAtom).prod else 0) else 0 := by
    intro v
    by_cases hg : Good v
    · obtain ⟨w₀, hw0, hw1, hw2⟩ := hg
      have e : (∑' w : Word, if w.map forgetStep = v then
          (if IsSegmentFrom p n p w then (w.map rawAtom).prod else 0) else 0) = (v.map P509.mv).prod := by
        rw [← word_raw_sum]
        refine tsum_congr fun w => ?_
        split_ifs with ha hb
        · rfl
        · by_contra hne
          exact hb (segment_congr p n p w₀ w (hw0.trans ha.symm) hw1 (Ne.symm hne) hw2)
        · rfl
      rw [e]
      refine (ENNReal.tsum_le_tsum fun l => ?_).trans (h v)
      split_ifs
      · refine mul_le_mul_left ?_ _
        unfold contentMass; split_ifs <;> simp
      · exact le_rfl
    · refine le_of_eq_of_le ?_ zero_le
      rw [ENNReal.tsum_eq_zero]
      intro l
      split_ifs with hl
      · by_contra hne
        have h3 := left_ne_zero_of_mul hne
        unfold contentMass at h3
        split_ifs at h3 with hs
        · refine hg ⟨l.map Prod.fst, by rw [List.map_map]; exact hl, fun h0 => h3 ?_, hs⟩
          exact le_antisymm ((cells_prod_le l).trans h0.le) zero_le
        · exact h3 rfl
      · rfl
  rw [h1]
  refine (ENNReal.tsum_le_tsum h2).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
  refine mul_le_of_le_one_right' (le_trans (le_of_eq ?_) (segment_sum p n p))
  refine tsum_congr fun w => ?_
  rw [tsum_eq_single (w.map forgetStep) (fun v hv => ite_eq_right hv.symm), ite_eq_left rfl]

end CriticalFK.P1399

import CriticalFK.P1893Tree

/-! P1987: a slot frame runs through a word (pure lists). If no partial sum of the word brings a side below 0, every step is legal, and at
the end each side is what is left of the old side at its least length, then new slots (label 0). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1987
open I01 P1893
open S08 (SlotFrame lengthStep)

/-- The frame after the word l. -/
def runF (w : SlotFrame) (l : List F14.Step) : SlotFrame := l.foldl survivor w

/-- Change of the side s along the word l. -/
def part (s : F14.Side) (l : List F14.Step) : ℤ := (l.map fun e => if e.side = s then e.increment else 0).sum

theorem runF_snoc (w : SlotFrame) (l : List F14.Step) (e : F14.Step) : runF w (l ++ [e]) = survivor (runF w l) e := by
  simp [runF, List.foldl_append]
theorem runF_append (w : SlotFrame) (l l' : List F14.Step) : runF w (l ++ l') = runF (runF w l) l' := by
  simp [runF, List.foldl_append]
theorem part_snoc (s : F14.Side) (l : List F14.Step) (e : F14.Step) : part s (l ++ [e]) = part s l + if e.side = s then e.increment else 0 := by
  simp [part]
theorem part_append (s : F14.Side) (l l' : List F14.Step) : part s (l ++ l') = part s l + part s l' := by simp [part]
@[simp] theorem part_nil (s : F14.Side) : part s [] = 0 := rfl

theorem side_replace (w : SlotFrame) (s s' : F14.Side) (xs : List ℕ) (a : ℕ) :
    (w.replace s xs a).sideList s' = if s = s' then xs else w.sideList s' := by
  cases s <;> cases s' <;> rfl

theorem get_lengths (w : SlotFrame) (s : F14.Side) : w.lengths.get s = (w.sideList s).length := by cases s <;> rfl

/-- One step. -/
theorem side_survivor {w : SlotFrame} {e : F14.Step} (hf : ∀ s runs, e = .face s runs → 0 < runs.length)
    (h : 0 ≤ ((w.sideList e.side).length : ℤ) + e.increment) : (lengthStep w.lengths e).isSome ∧ ∀ s, (survivor w e).sideList s =
      if e.side = s then (w.sideList s).take (((w.sideList s).length : ℤ) + e.increment).toNat ++
        List.replicate (e.increment).toNat 0 else w.sideList s := by
  cases e with
  | bridge s j =>
    simp only [F14.Step.side, F14.Step.increment] at h
    refine ⟨?_, fun s' => ?_⟩
    · rw [lengthStep, get_lengths, ite_eq_left (by omega)]; rfl
    · change (w.replace s _ _).sideList s' = _
      rw [side_replace]
      by_cases hs : s = s'
      · subst hs
        rw [ite_eq_left rfl, ite_eq_left (show (F14.Step.bridge s j).side = s from rfl)]
        simp only [F14.Step.increment]
        rw [show (-(j : ℤ) - 2).toNat = 0 by omega, List.replicate_zero, List.append_nil]
        exact congrArg (List.take · _) (by omega)
      · rw [ite_eq_right hs, ite_eq_right (show ¬ (F14.Step.bridge s j).side = s' from hs)]
  | face s runs =>
    have h0 := hf s runs rfl
    simp only [F14.Step.side, F14.Step.increment] at h
    refine ⟨?_, fun s' => ?_⟩
    · rw [lengthStep, get_lengths, ite_eq_left ⟨h0, by omega⟩]; rfl
    · change (if runs.length = 1 then w.replace s _ _ else w.replace s _ _).sideList s' = _
      by_cases hs : s = s'
      · subst hs
        rw [ite_eq_left (show (F14.Step.face s runs).side = s from rfl)]
        simp only [F14.Step.increment]
        by_cases h1 : runs.length = 1
        · rw [ite_eq_left h1, side_replace, ite_eq_left rfl, h1, show (((1 : ℕ) : ℤ) - 2).toNat = 0 by omega, List.replicate_zero,
            List.append_nil, List.dropLast_eq_take]
          exact congrArg (List.take · _) (by omega)
        · rw [ite_eq_right h1, side_replace, ite_eq_left rfl, List.take_of_length_le (by omega)]
          exact congrArg (fun n => _ ++ List.replicate n 0) (by omega)
      · rw [ite_eq_right (show ¬ (F14.Step.face s runs).side = s' from hs)]
        by_cases h1 : runs.length = 1
        · rw [ite_eq_left h1, side_replace, ite_eq_right hs]
        · rw [ite_eq_right h1, side_replace, ite_eq_right hs]

/-- m is the least length of the side s of w along the word l. -/
def IsLow (w : SlotFrame) (l : List F14.Step) (s : F14.Side) (m : ℕ) : Prop :=
  (∀ t ≤ l.length, (m : ℤ) ≤ (w.sideList s).length + part s (l.take t)) ∧ ∃ t ≤ l.length, (m : ℤ) = (w.sideList s).length + part s (l.take t)

theorem low_ex {w : SlotFrame} {l : List F14.Step} {s : F14.Side} (h : ∀ t ≤ l.length, 0 ≤ ((w.sideList s).length : ℤ) + part s (l.take t)) :
    ∃ m, IsLow w l s m := by
  obtain ⟨t, ht, h1⟩ := Finset.exists_min_image (Finset.range (l.length + 1)) (fun t => ((w.sideList s).length : ℤ) + part s (l.take t)) ⟨0, by simp⟩
  have ht' : t ≤ l.length := by have := Finset.mem_range.1 ht; omega
  refine ⟨(((w.sideList s).length : ℤ) + part s (l.take t)).toNat, fun u hu => ?_, t, ht', Int.toNat_of_nonneg (h t ht')⟩
  rw [Int.toNat_of_nonneg (h t ht')]
  exact h1 u (Finset.mem_range.2 (by omega))

/-- **A frame runs through a word.** -/
theorem run_word (w : SlotFrame) (l : List F14.Step) (hf : ∀ e ∈ l, ∀ s runs, e = .face s runs → 0 < runs.length)
    (h : ∀ s, ∀ t ≤ l.length, 0 ≤ ((w.sideList s).length : ℤ) + part s (l.take t)) :
    (∀ t e, l[t]? = some e → (lengthStep (runF w (l.take t)).lengths e).isSome) ∧
      ∀ s m, IsLow w l s m → m ≤ (w.sideList s).length ∧ (m : ℤ) ≤ (w.sideList s).length + part s l ∧
        (runF w l).sideList s = (w.sideList s).take m ++ List.replicate (((w.sideList s).length : ℤ) + part s l - m).toNat 0 := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun t e he => by simp at he, fun s m hm => ?_⟩
    obtain ⟨t, -, ht⟩ := hm.2
    have hm' : m = (w.sideList s).length := by simpa using ht
    subst hm'
    simp [runF]
  | append_singleton l e ih =>
    have htake : ∀ t ≤ l.length, (l ++ [e]).take t = l.take t := fun t ht => List.take_append_of_le_length ht
    have hfull : (l ++ [e]).take (l.length + 1) = l ++ [e] := List.take_of_length_le (by simp)
    obtain ⟨ih1, ih2⟩ := ih (fun e he => hf e (List.mem_append_left _ he)) fun s t ht => by
      have := h s t (by rw [List.length_append]; omega)
      rwa [htake t ht] at this
    have hlen : ∀ s, (((runF w l).sideList s).length : ℤ) = (w.sideList s).length + part s l := by
      intro s
      obtain ⟨m, hm⟩ := low_ex (w := w) (l := l) (s := s) fun t ht => by
        have := h s t (by rw [List.length_append]; omega)
        rwa [htake t ht] at this
      obtain ⟨a1, a2, a3⟩ := ih2 s m hm
      rw [a3, List.length_append, List.length_take, List.length_replicate]
      omega
    have hs1 := side_survivor (w := runF w l) (e := e) (fun s runs he => hf e (by simp) s runs he) (by
      have := h e.side (l.length + 1) (by simp)
      rw [hfull, part_snoc, ite_eq_left rfl] at this
      rw [hlen]; omega)
    refine ⟨fun t e' he => ?_, fun s m hm => ?_⟩
    · rcases Nat.lt_or_ge t l.length with ht | ht
      · rw [List.getElem?_append_left ht] at he
        rw [htake t ht.le]; exact ih1 t e' he
      · have ht' : t = l.length := by
          have := (List.getElem?_eq_some_iff.1 he).1
          rw [List.length_append, List.length_singleton] at this; omega
        subst ht'
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at he
        cases he
        rw [htake _ le_rfl, List.take_length]; exact hs1.1
    · obtain ⟨m', hm'⟩ := low_ex (w := w) (l := l) (s := s) fun t ht => by
        have := h s t (by rw [List.length_append]; omega)
        rwa [htake t ht] at this
      obtain ⟨a1, a2, a3⟩ := ih2 s m' hm'
      have b1 := hm.1 (l.length + 1) (by simp)
      rw [hfull] at b1
      have b2 : m ≤ m' := by
        obtain ⟨t, ht, h1⟩ := hm'.2
        have := hm.1 t (by rw [List.length_append]; omega)
        rw [htake t ht] at this; omega
      have b3 : m = m' ∨ (m : ℤ) = (w.sideList s).length + part s (l ++ [e]) := by
        obtain ⟨t, ht, h1⟩ := hm.2
        rw [List.length_append, List.length_singleton] at ht
        rcases Nat.lt_or_ge l.length t with h2 | h2
        · obtain rfl : t = l.length + 1 := by omega
          rw [hfull] at h1; exact .inr h1
        · rw [htake t h2] at h1
          have := hm'.1 t h2
          left; omega
      refine ⟨b2.trans a1, b1, ?_⟩
      rw [runF_snoc, hs1.2 s]
      have hl := hlen s
      split_ifs with hs
      · rw [part_snoc, ite_eq_left hs] at b1 b3 ⊢
        rw [hl]
        rw [a3, List.take_append, List.take_take, List.length_take, List.take_replicate, List.append_assoc, List.replicate_append_replicate,
          min_eq_left a1]
        have hi : e.increment < 0 ∨ 0 ≤ e.increment := lt_or_ge _ _
        congr 2 <;> omega
      · rw [part_snoc, ite_eq_right hs, add_zero] at b1 b3 ⊢
        rw [a3]
        obtain rfl : m = m' := by omega
        rfl

/-- The length of a side after the word. -/
theorem run_length (w : SlotFrame) (l : List F14.Step) (hf : ∀ e ∈ l, ∀ s runs, e = .face s runs → 0 < runs.length)
    (h : ∀ s, ∀ t ≤ l.length, 0 ≤ ((w.sideList s).length : ℤ) + part s (l.take t)) (s : F14.Side) :
    (((runF w l).sideList s).length : ℤ) = (w.sideList s).length + part s l := by
  obtain ⟨m, hm⟩ := low_ex (h s)
  obtain ⟨a1, a2, a3⟩ := (run_word w l hf h).2 s m hm
  rw [a3, List.length_append, List.length_take, List.length_replicate]; omega

/-- A word all of whose steps are legal has no partial sum below 0, so `run_word` applies to it. -/
theorem run_legal (w : SlotFrame) (l : List F14.Step) (h : ∀ t e, l[t]? = some e → (lengthStep (runF w (l.take t)).lengths e).isSome) :
    (∀ e ∈ l, ∀ s runs, e = .face s runs → 0 < runs.length) ∧ ∀ s, ∀ t ≤ l.length, 0 ≤ ((w.sideList s).length : ℤ) + part s (l.take t) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨by simp, fun s t _ => by simp⟩
  | append_singleton l e ih =>
    have htake : ∀ t ≤ l.length, (l ++ [e]).take t = l.take t := fun t ht => List.take_append_of_le_length ht
    obtain ⟨h1, h2⟩ := ih fun t e' he => by
      have ht := (List.getElem?_eq_some_iff.1 he).1
      have := h t e' (by rw [List.getElem?_append_left ht]; exact he)
      rwa [htake t ht.le] at this
    have h3 := h l.length e (by simp)
    rw [htake _ le_rfl, List.take_length] at h3
    have hl := fun s => run_length w l h1 h2 s
    have h4 : (∀ s runs, e = .face s runs → 0 < runs.length) ∧ 0 ≤ (((runF w l).sideList e.side).length : ℤ) + e.increment := by
      cases e with
      | bridge s j =>
        rw [lengthStep, get_lengths] at h3
        refine ⟨by simp, ?_⟩
        simp only [F14.Step.side, F14.Step.increment]
        by_contra hn
        rw [ite_eq_right (by omega)] at h3; simp at h3
      | face s runs =>
        rw [lengthStep, get_lengths] at h3
        have : 0 < runs.length ∧ 2 ≤ ((runF w l).sideList s).length + runs.length := by
          by_contra hn
          rw [ite_eq_right hn] at h3; simp at h3
        refine ⟨fun s' runs' he => by cases he; exact this.1, ?_⟩
        simp only [F14.Step.side, F14.Step.increment]; omega
    refine ⟨fun e' he => ?_, fun s t ht => ?_⟩
    · rcases List.mem_append.1 he with he | he
      · exact h1 e' he
      · rw [List.mem_singleton.1 he]; exact h4.1
    · rw [List.length_append, List.length_singleton] at ht
      rcases Nat.lt_or_ge l.length t with h5 | h5
      · rw [List.take_of_length_le (by simp; omega), part_snoc]
        split_ifs with hs
        · subst hs; have := h4.2; rw [hl] at this; omega
        · have := hl s; omega
      · rw [htake t h5]; exact h2 s t h5

/-- A sequence of frames which follows the rule of the survivors. -/
theorem run_eq {F : ℕ → SlotFrame} {l : List F14.Step} (h : ∀ (t : ℕ) (e : F14.Step), l[t]? = some e → F (t+1) = survivor (F t) e) :
    ∀ t ≤ l.length, F t = runF (F 0) (l.take t)
  | 0, _ => by simp [runF]
  | t+1, ht => by
    have h1 : l[t]? = some l[t] := List.getElem?_eq_getElem (by omega)
    rw [h t _ h1, run_eq h t (by omega), List.take_add_one, h1, Option.toList_some, runF_snoc]

end CriticalFK.P1987

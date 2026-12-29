import CriticalFK.S08StatementsPeeling

/-! L5.10a: occurrence surgery on the two side lists. No hypothesis. -/
namespace CriticalFK.P160
open F14 S08

theorem bridge_eq (b : SlotFrame) (s : Side) (j p : ℕ) :
    bridgeSlots b s j p = if b.active = b.target then none else
      if j + 2 ≤ (b.sideList s).length then
        ((b.sideList s)[(b.sideList s).length - j - 1]?).bind fun d =>
        ((b.sideList s)[(b.sideList s).length - j - 2]?).bind fun a =>
        if d = p ∧ p ≠ b.target ∧ a ≠ b.target then
          some (b.replace s ((b.sideList s).take ((b.sideList s).length - j - 2)) a) else none
      else none := rfl

theorem face_eq (b : SlotFrame) (s : Side) (k : ℕ) (xs : List ℕ) (e : Bool) :
    faceSlots b s k xs e = if b.active = b.target then none else
      if k = 1 then if e ∧ xs = [] then
        ((b.sideList s).getLast?).bind fun a =>
        if a = b.target then none else some (b.replace s (b.sideList s).dropLast a) else none
      else if 2 ≤ k ∧ xs.length = k - 1 ∧ b.target ∉ xs then
        (xs.getLast?).bind fun a => some (b.replace s (b.sideList s ++ xs.dropLast) a)
      else none := rfl

theorem bridge_left {t a : ℕ} {l r : List ℕ} {j paired : ℕ} {c : SlotFrame}
    (h : bridgeSlots ⟨t, a, l, r⟩ .left j paired = some c) :
    j + 2 ≤ l.length ∧ c.target = t ∧ c.active ≠ t ∧ c.right = r ∧
      c.left = l.take (l.length - j - 2) ∧ l[l.length - j - 2]? = some c.active := by
  rw [bridge_eq] at h
  split_ifs at h with h1 h2
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨d, hd, x, hx, h⟩ := h
  split_ifs at h with h3
  cases h
  exact ⟨h2, rfl, h3.2.2, rfl, rfl, hx⟩

theorem take_snoc_sublist {l : List ℕ} {i x : ℕ} (h : l[i]? = some x) :
    (l.take i ++ [x]).Sublist l := by
  have : l.take i ++ [x] = l.take (i + 1) := by
    rw [List.take_add_one, h]; rfl
  rw [this]
  exact List.take_sublist _ _

theorem valid_left {t a : ℕ} {l r : List ℕ} {l' : List ℕ} {a' : ℕ}
    (hb : (SlotFrame.mk t a l r).Valid) (h : (l' ++ [a']).Sublist l) :
    (SlotFrame.mk t a' l' r).Valid := by
  unfold SlotFrame.Valid SlotFrame.slots at *
  refine hb.sublist (List.Sublist.cons_cons _ (List.Sublist.append ?_ (List.Sublist.refl _)))
  exact h.trans (List.sublist_append_left _ _)

/-- Exchange of the two sides. -/
def swap (b : SlotFrame) : SlotFrame := ⟨b.target, b.active, b.right, b.left⟩

theorem swap_valid {b : SlotFrame} : (swap b).Valid ↔ b.Valid := by
  unfold SlotFrame.Valid SlotFrame.slots swap
  simp only [List.nodup_cons]
  refine and_congr ?_ ?_
  · simp only [List.mem_append, List.mem_reverse, List.mem_singleton]; tauto
  · rw [← List.nodup_reverse]; simp

theorem swap_slots {b : SlotFrame} {x : ℕ} : x ∈ (swap b).slots ↔ x ∈ b.slots := by
  simp only [SlotFrame.slots, swap, List.mem_cons, List.mem_append, List.mem_reverse,
    List.not_mem_nil, or_false]
  tauto

theorem bridge_swap (b : SlotFrame) (j p : ℕ) :
    bridgeSlots (swap b) .left j p = (bridgeSlots b .right j p).map swap := by
  rw [bridge_eq, bridge_eq]
  change (if b.active = b.target then _ else _) = _
  simp only [SlotFrame.sideList, SlotFrame.replace, swap]
  by_cases h1 : b.active = b.target
  · simp [h1]
  by_cases h2 : j + 2 ≤ b.right.length
  · simp only [h1, h2, ite_true, ite_false]
    cases b.right[b.right.length - j - 1]? <;> try rfl
    cases b.right[b.right.length - j - 2]? <;> try rfl
    simp only [Option.bind_some]
    rename_i d a
    by_cases h3 : d = p ∧ p ≠ b.target ∧ a ≠ b.target
    · simp only [h3, ne_eq, not_false_eq_true, and_self, ite_true, Option.map_some, swap]
    · simp only [h3, ite_false, Option.map_none]
  · simp [h1, h2]

theorem face_swap (b : SlotFrame) (k : ℕ) (xs : List ℕ) (e : Bool) :
    faceSlots (swap b) .left k xs e = (faceSlots b .right k xs e).map swap := by
  rw [face_eq, face_eq]
  simp only [SlotFrame.sideList, SlotFrame.replace, swap]
  by_cases h1 : b.active = b.target
  · simp [h1]
  by_cases h2 : k = 1
  · by_cases h3 : e = true ∧ xs = []
    · cases b.right.getLast? with
      | none => simp [h1, h2, h3]
      | some a => by_cases h4 : a = b.target <;> simp [h1, h2, h3, h4, swap]
    · simp only [h1, h2, h3, ite_true, ite_false, Option.map_none]
  · by_cases h3 : 2 ≤ k ∧ xs.length = k - 1 ∧ b.target ∉ xs
    · cases xs.getLast? <;>
        simp only [h1, h2, h3, ite_true, ite_false, Option.bind_some, Option.bind_none,
          Option.map_none, Option.map_some, swap, not_false_eq_true, and_self]
    · simp only [h1, h2, h3, ite_false, Option.map_none]

theorem bridge_rule_left (b : SlotFrame) (j p : ℕ) (c : SlotFrame) (hb : b.Valid)
    (h : bridgeSlots b .left j p = some c) :
    c.Valid ∧ c.target = b.target ∧ c.active ≠ b.target ∧ j + 2 ≤ b.left.length ∧
      c.left.length = b.left.length - j - 2 ∧ c.right = b.right := by
  obtain ⟨t, a, l, r⟩ := b
  obtain ⟨t', a', l', r'⟩ := c
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := bridge_left h
  simp only at h1 h2 h3 h4 h5 h6
  subst h2 h4 h5
  refine ⟨valid_left hb (take_snoc_sublist h6), rfl, h3, h1, ?_, rfl⟩
  simp only [List.length_take]; omega

theorem face_rule_left (b : SlotFrame) (k : ℕ) (xs : List ℕ) (e : Bool) (c : SlotFrame)
    (hb : b.Valid) (hx : xs.Nodup) (hd : ∀ a ∈ xs, a ∉ b.slots)
    (h : faceSlots b .left k xs e = some c) :
    c.Valid ∧ c.target = b.target ∧ c.active ≠ b.target ∧
      (c.left.length : ℤ) = (b.left.length : ℤ) + k - 2 ∧ c.right = b.right := by
  obtain ⟨t, a, l, r⟩ := b
  rw [face_eq] at h
  simp only [SlotFrame.sideList, SlotFrame.replace] at h
  split_ifs at h with h1 h2 h3 h4
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx', h⟩ := h
    split_ifs at h with h5
    cases h
    have hl : l.dropLast ++ [x] = l := List.dropLast_append_getLast? x hx'
    refine ⟨valid_left hb (by rw [hl]), rfl, h5, ?_, rfl⟩
    have := congrArg List.length hl
    simp only [List.length_append, List.length_singleton] at this
    simp only [h2]; omega
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx', h⟩ := h
    cases h
    have hl : xs.dropLast ++ [x] = xs := List.dropLast_append_getLast? x hx'
    have hxm : x ∈ xs := List.mem_of_getLast? hx'
    refine ⟨?_, rfl, fun h5 => h4.2.2 (by have h6 : x = t := h5; rwa [← h6]), ?_, rfl⟩
    · unfold SlotFrame.Valid SlotFrame.slots at *
      simp only at hb hd ⊢
      have e1 : t :: (l ++ xs.dropLast ++ [x] ++ r.reverse) = t :: (l ++ xs ++ r.reverse) := by
        rw [List.append_assoc l, hl]
      rw [e1]
      simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
        List.mem_reverse, List.nodup_reverse, List.not_mem_nil, or_false, not_or] at hb hd ⊢
      grind
    · have := congrArg List.length hl
      simp only [List.length_append, List.length_singleton] at this ⊢
      omega

theorem run_append (b : SideLengths) (w v : List Step) :
    runLengths b (w ++ v) = (runLengths b w).bind (fun c => runLengths c v) := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    simp only [List.cons_append, runLengths]
    cases lengthStep b a with
    | none => rfl
    | some c => exact ih c

theorem L5_10a_of : S08.L5_10a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, run_append⟩
  · intro b s j p c hb h
    cases s with
    | left =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := bridge_rule_left b j p c hb h
      refine ⟨h1, h2, h3, h4, ?_⟩
      simp only [SlotFrame.lengths, SideLengths.set, SlotFrame.sideList, h5, h6]
    | right =>
      have hs := bridge_swap b j p
      rw [h] at hs
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := bridge_rule_left (swap b) j p _ (swap_valid.2 hb) hs
      refine ⟨swap_valid.1 h1, h2, h3, h4, ?_⟩
      simp only [swap] at h5 h6
      simp only [SlotFrame.lengths, SideLengths.set, SlotFrame.sideList, h5, h6]
  · intro b s k xs e c hb hx hd h
    cases s with
    | left =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := face_rule_left b k xs e c hb hx hd h
      exact ⟨h1, h2, h3, h4, congrArg List.length h5⟩
    | right =>
      have hs := face_swap b k xs e
      rw [h] at hs
      obtain ⟨h1, h2, h3, h4, h5⟩ := face_rule_left (swap b) k xs e _ (swap_valid.2 hb) hx
        (fun a ha h => hd a ha (swap_slots.1 h)) hs
      exact ⟨swap_valid.1 h1, h2, h3, h4, congrArg List.length h5⟩
  · rintro b (⟨s, j, p⟩ | ⟨s, k, xs, e⟩) hb
    · simp [applySlot, bridgeSlots, hb]
    · simp [applySlot, faceSlots, hb]
  · intro L R j hj
    refine ⟨?_, ?_, ?_⟩
    · exact bridge_switch hj
    · intro h hh
      have := bridge_survival_iff (R := R) hj ⟨.left, h⟩
      simp only [reduceCtorEq, false_or] at this
      change bridgeTrack L R j ⟨.left, h⟩ = none ↔ _
      rw [← not_iff_not, ← ne_eq, this]; omega
    · intro h _ h2
      simp only [detachedHeight, SideLengths.get]; omega
  · intro L R j hj
    have := bridge_switch (R := L) hj
    simp only [bridgeOccurrence, Side.other, this, Option.map_some]

end CriticalFK.P160

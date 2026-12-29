import CriticalFK.P1595Walk

/-! P1595: which slots of a caller are eligible is read off its steps: neither the map nor the target enters. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1595
open I01 S03 S08 S48 P490 P656 P659 F14

/-- The eligible places on a rim. -/
def marksOf (e : List ℕ) (l : List ℕ) : List Bool := l.map fun t => decide (t ∈ e)

/-- The pattern after one step; new slots are not eligible. -/
def nextMarks (p : List Bool) : Step → List Bool
  | .bridge .left j => p.drop (j + 2)
  | .bridge .right j => (p[p.length - j - 2]?).toList ++ (p.drop 1).take (p.length - j - 3)
  | .face .left runs => List.replicate (runs.length - 1) false ++ p.drop 1
  | .face .right runs => if runs.length = 1 then p.getLast?.toList ++ (p.drop 1).dropLast
      else false :: p.drop 1 ++ List.replicate (runs.length - 2) false

/-- The pattern of a detached bridge disk. -/
def childMarks (p : List Bool) : Step → List Bool
  | .bridge .left j => (p.drop 1).take j
  | .bridge .right j => p.drop (p.length - j)
  | .face _ _ => []

theorem marks_new {e l : List ℕ} (h : ∀ t ∈ l, t ∉ e) : marksOf e l = List.replicate l.length false := by
  rw [marksOf, List.eq_replicate_iff]
  refine ⟨by simp, fun b hb => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hb
  simpa using h t ht

/-- One slot instruction on the rim, as a list from the active slot. -/
theorem rim_bridge {b c : SlotFrame} {s : Side} {j q : ℕ} (h : bridgeSlots b s j q = some c) :
    j + 2 ≤ (b.sideList s).length ∧ frameRim c = match s with
      | .left => (frameRim b).drop (j + 2)
      | .right => ((frameRim b)[(frameRim b).length - j - 2]?).toList ++
          ((frameRim b).drop 1).take ((frameRim b).length - j - 3) := by
  obtain ⟨t, a, l, r⟩ := b
  rw [P160.bridge_eq] at h
  split_ifs at h with h1 h2
  refine ⟨h2, ?_⟩
  cases s with
  | left =>
    simp only [SlotFrame.sideList] at h h2
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with h3
    cases h
    simp only [frameRim, SlotFrame.replace]
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    rw [List.drop_succ_cons, List.drop_append_of_le_length (by simp; omega)]
    rw [show l.reverse.drop (j + 1) = l[l.length - j - 2] :: (l.take (l.length - j - 2)).reverse from ?_]
    · rfl
    · rw [List.drop_reverse, show l.length - (j + 1) = (l.length - j - 2) + 1 by omega,
        List.take_add_one, List.getElem?_eq_getElem hlt]
      simp
  | right =>
    simp only [SlotFrame.sideList] at h h2
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with h3
    cases h
    simp only [frameRim, SlotFrame.replace]
    have hL : (a :: (l.reverse ++ t :: r)).length = l.length + r.length + 2 := by simp; omega
    have e1 : (a :: (l.reverse ++ t :: r))[(a :: (l.reverse ++ t :: r)).length - j - 2]? = some u := by
      rw [hL, show l.length + r.length + 2 - j - 2 = (l.reverse.length + ((r.length - j - 2) + 1)) + 1 by
        simp; omega, List.getElem?_cons_succ, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, List.getElem?_cons_succ, hu]
    rw [e1, hL, show l.length + r.length + 2 - j - 3 = l.reverse.length + ((r.length - j - 2) + 1) by
      simp; omega]
    simp [List.take_append]

theorem rim_face {b c : SlotFrame} {s : Side} {m : ℕ} {xs : List ℕ} {e : Bool} (h : faceSlots b s m xs e = some c) :
    (m = 1 ∧ frameRim c = match s with
      | .left => (frameRim b).drop 1
      | .right => (frameRim b).getLast?.toList ++ ((frameRim b).drop 1).dropLast) ∨
    (2 ≤ m ∧ ∃ u ys, xs = ys ++ [u] ∧ ys.length + 2 = m ∧ frameRim c = match s with
      | .left => u :: ys.reverse ++ (frameRim b).drop 1
      | .right => u :: (frameRim b).drop 1 ++ ys) := by
  obtain ⟨t, a, l, r⟩ := b
  rw [P160.face_eq] at h
  split_ifs at h with h1 h2 h3 h4
  · left
    refine ⟨h2, ?_⟩
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with h5
    cases h
    cases s <;> simp only [SlotFrame.sideList] at hu <;>
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hu <;>
      simp only [frameRim, SlotFrame.replace, SlotFrame.sideList, List.dropLast_concat]
    · simp
    · rw [show a :: (l.reverse ++ t :: (ys ++ [u])) = (a :: (l.reverse ++ t :: ys)) ++ [u] by simp,
        List.getLast?_concat, List.drop_append_of_le_length (by simp), List.dropLast_concat]
      simp
  · right
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hu
    refine ⟨h4.1, u, ys, rfl, by have := h4.2.1; simp at this; omega, ?_⟩
    cases s <;> simp [frameRim, SlotFrame.replace, SlotFrame.sideList]

variable {k : ℕ} {x : FiniteSample k}

theorem event_marks {z : PeelState (ST1.representative x.1.1)} {a : PeelEvent (ST1.representative x.1.1)}
    (ha : IsPeelEvent x z a) {e : List ℕ} (ho : P799.OldBoundary e z.disk) :
    marksOf e (frameRim a.after.frame) = nextMarks (marksOf e (frameRim z.frame)) a.step ∧
    ∀ s j, a.step = .bridge s j → marksOf e a.child.boundary = childMarks (marksOf e (frameRim z.frame)) a.step := by
  have hb := P799.bridgeBoundaries_of k x z a ha
  obtain ⟨hz, hZ, hs, hl, hm⟩ := id ha
  rcases a with ⟨step, inst, C, Z⟩
  dsimp only at hz hZ hs hl hm hb ⊢
  cases step with
  | bridge s j =>
    cases inst with
    | face => cases hm
    | bridge s' j' q =>
      obtain ⟨rfl, rfl, -⟩ := hm
      obtain ⟨h1, h2⟩ := rim_bridge hs
      constructor
      · rw [h2]
        cases s <;> simp only [marksOf, nextMarks, List.map_drop, List.map_append, List.map_take,
          List.length_map, List.getElem?_map, Option.toList_map]
      · intro s' j' he
        cases he
        rw [hb s j rfl]
        cases s with
        | left =>
          simp only [SlotFrame.sideList] at h1
          simp only [marksOf, childMarks, P799.bridgeList, SlotFrame.sideList, frameRim, ← List.map_drop, ← List.map_take]
          congr 1
          rw [List.drop_succ_cons, List.drop_zero, List.take_append_of_le_length (by simp; omega), List.take_reverse]
        | right =>
          simp only [SlotFrame.sideList] at h1
          simp only [marksOf, childMarks, P799.bridgeList, SlotFrame.sideList, frameRim, ← List.map_drop, List.length_map]
          congr 1
          rw [show (z.frame.active :: (z.frame.left.reverse ++ z.frame.target :: z.frame.right)).length - j =
            ((z.frame.active :: (z.frame.left.reverse ++ [z.frame.target])).length) + (z.frame.right.length - j) by
              simp; omega]
          rw [show z.frame.active :: (z.frame.left.reverse ++ z.frame.target :: z.frame.right) =
            (z.frame.active :: (z.frame.left.reverse ++ [z.frame.target])) ++ z.frame.right by simp,
            List.drop_append]
          simp
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face s' m xs co =>
      obtain ⟨rfl, rfl, -, hx, -⟩ := hm
      refine ⟨?_, fun s j h => by cases h⟩
      have hnew : ∀ t ∈ xs, t ∉ e := by
        intro t ht hte
        obtain ⟨h1, h2⟩ := hx t ht
        obtain ⟨i, -, d, -, hd⟩ := (boundary_mem _).1 h1
        obtain ⟨-, ⟨f, -, hf⟩⟩ := event_sub ha
        dsimp only at hf
        rw [hf d] at hd
        obtain ⟨i', hi'⟩ := ho (f d) (hd ▸ hte)
        obtain ⟨i'', hi'', hb''⟩ := (show Slot z.disk.filling.2 (f d) from ⟨i', hi'⟩).lt
        exact h2 ((boundary_mem _).2 ⟨i'', hi'', f d, hb'', hd⟩)
      rcases rim_face hs with ⟨h1, h2⟩ | ⟨h1, u, ys, rfl, h3, h2⟩
      · rw [h2]
        cases s <;> simp only [marksOf, nextMarks, h1, ite_true, List.map_drop, List.map_append,
          List.map_dropLast, List.getLast?_map, Option.toList_map]
        simp
      · have hu : u ∉ e := hnew u (by simp)
        have hy : marksOf e ys = List.replicate ys.length false := marks_new fun t ht => hnew t (by simp [ht])
        have hy' : marksOf e ys.reverse = List.replicate ys.length false := by
          simpa using marks_new (e := e) (l := ys.reverse) fun t ht => hnew t (by simp at ht; simp [ht])
        rw [h2]
        cases s
        · rw [nextMarks, show runs.length - 1 = ys.length + 1 by omega, List.replicate_succ, ← hy']
          simp [marksOf, hu]
        · rw [nextMarks, ite_eq_right (by omega), show runs.length - 2 = ys.length by omega, ← hy]
          simp [marksOf, hu]

/-- **Equal steps and equal patterns give equal patterns of the bridge children**, in two maps. -/
theorem trace_marks {k' : ℕ} {x' : FiniteSample k'} (fuel : ℕ) : ∀ (fuel' : ℕ)
    (z : PeelState (ST1.representative x.1.1)) (z' : PeelState (ST1.representative x'.1.1)) (e e' : List ℕ),
    P799.OldBoundary e z.disk → P799.OldBoundary e' z'.disk →
    marksOf e (frameRim z.frame) = marksOf e' (frameRim z'.frame) → ∀ L,
    ((peelTrace x fuel z).take L).map (·.step) = ((peelTrace x' fuel' z').take L).map (·.step) →
    ∀ (i : ℕ) (a : PeelEvent (ST1.representative x.1.1)) (a' : PeelEvent (ST1.representative x'.1.1)),
      ((peelTrace x fuel z).take L)[i]? = some a → ((peelTrace x' fuel' z').take L)[i]? = some a' →
      ∀ s j, a.step = .bridge s j → marksOf e a.child.boundary = marksOf e' a'.child.boundary := by
  induction fuel with
  | zero => intro fuel' z z' e e' _ _ _ L _ i a a' ha; simp [peelTrace] at ha
  | succ fuel ih =>
    intro fuel' z z' e e' ho ho' hm L hs i a a' ha ha' s j hj
    cases L with
    | zero => simp at ha
    | succ L =>
    cases fuel' with
    | zero => simp [peelTrace] at ha'
    | succ fuel' =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at ha
    | some b =>
    cases hn' : nextPeel x' z' with
    | none => simp [peelTrace, hn'] at ha'
    | some b' =>
      simp only [peelTrace, hn, hn', List.take_succ_cons, List.map_cons, List.cons.injEq] at ha ha' hs
      have h1 := event_marks (nextPeel_some hn) ho
      have h2 := event_marks (nextPeel_some hn') ho'
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha ha'
        subst ha ha'
        rw [h1.2 s j hj, h2.2 s j (hs.1 ▸ hj), hm, hs.1]
      | succ i =>
        simp only [List.getElem?_cons_succ] at ha ha'
        exact ih fuel' b.after b'.after e e' (P799.oldBoundary_after (nextPeel_some hn) ho)
          (P799.oldBoundary_after (nextPeel_some hn') ho') (by rw [h1.1, h2.1, hm, hs.1]) L hs.2 i a a' ha ha' s j hj

end CriticalFK.P1595

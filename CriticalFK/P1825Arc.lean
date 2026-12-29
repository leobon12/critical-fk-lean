import CriticalFK.P1291Frame
import CriticalFK.P799Boundary
import CriticalFK.P964Pool

/-! P1825: the slots of an old rim R which are still on the boundary of an explored state form one piece, in the old order. The
core of a frame is its boundary without the active slot: a bridge cuts off an end of the core, a face adds new slots at an
end. (The plan of the proof is that of the draft `P1559Core.lean`, which does not compile.) -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1825
open I01 S03 S08 S48 P656 P1291

/-- L is a piece of R with slots outside of R before and after it. -/
def Arc (R L : List ℕ) : Prop := ∃ X B Y N M, R = X ++ B ++ Y ∧ L = N ++ B ++ M ∧
  (∀ g ∈ N, g ∉ R) ∧ ∀ g ∈ M, g ∉ R

theorem Arc.refl (R : List ℕ) : Arc R R := ⟨[], R, [], [], [], by simp, by simp, by simp, by simp⟩

theorem Arc.drop {R L : List ℕ} (h : Arc R L) (n : ℕ) : Arc R (L.drop n) := by
  obtain ⟨X, B, Y, N, M, h1, h2, h3, h4⟩ := h
  refine ⟨X ++ B.take (n - N.length), B.drop (n - N.length), Y, N.drop n,
    M.drop (n - (N.length + B.length)), ?_, ?_, fun g hg => h3 g (List.mem_of_mem_drop hg),
    fun g hg => h4 g (List.mem_of_mem_drop hg)⟩
  · rw [h1, List.append_assoc X (List.take _ _), List.take_append_drop]
  · rw [h2, List.drop_append, List.drop_append, List.length_append]

theorem Arc.take {R L : List ℕ} (h : Arc R L) (n : ℕ) : Arc R (L.take n) := by
  obtain ⟨X, B, Y, N, M, h1, h2, h3, h4⟩ := h
  refine ⟨X, B.take (n - N.length), B.drop (n - N.length) ++ Y, N.take n,
    M.take (n - (N.length + B.length)), ?_, ?_, fun g hg => h3 g (List.mem_of_mem_take hg),
    fun g hg => h4 g (List.mem_of_mem_take hg)⟩
  · rw [h1, List.append_assoc X, List.append_assoc X, ← List.append_assoc (List.take _ _), List.take_append_drop]
  · rw [h2, List.take_append, List.take_append, List.length_append]

theorem Arc.pad {R L U V : List ℕ} (h : Arc R L) (hU : ∀ g ∈ U, g ∉ R) (hV : ∀ g ∈ V, g ∉ R) :
    Arc R (U ++ L ++ V) := by
  obtain ⟨X, B, Y, N, M, h1, h2, h3, h4⟩ := h
  refine ⟨X, B, Y, U ++ N, M ++ V, h1, by rw [h2]; simp [List.append_assoc], ?_, ?_⟩
  · intro g hg; rcases List.mem_append.1 hg with h | h
    exacts [hU g h, h3 g h]
  · intro g hg; rcases List.mem_append.1 hg with h | h
    exacts [h4 g h, hV g h]

/-- The boundary without the active slot. -/
def core (f : SlotFrame) : List ℕ := f.left.reverse ++ f.target :: f.right

theorem core_eq (f : SlotFrame) : core f = (frameRim f).drop 1 := rfl

/-- One slot instruction. -/
theorem arc_slot {R : List ℕ} {f f' : SlotFrame} {inst : SlotInstruction} (h : Arc R (core f))
    (hi : applySlot f inst = some f') (hn : ∀ s k xs e, inst = .face s k xs e → ∀ g ∈ xs, g ∉ R) :
    Arc R (core f') := by
  cases inst with
  | bridge s j p =>
    change bridgeSlots f s j p = some f' at hi
    rw [P160.bridge_eq] at hi
    split_ifs at hi with h1 h2
    simp only [Option.bind_eq_some_iff] at hi
    obtain ⟨d, -, a, -, hi⟩ := hi
    split_ifs at hi with h3
    cases hi
    cases s with
    | left =>
      have e : core (f.replace .left ((f.sideList .left).take ((f.sideList .left).length - j - 2)) a) =
          (core f).drop (f.left.length - (f.left.length - j - 2)) := by
        simp only [core, SlotFrame.replace, SlotFrame.sideList]
        rw [List.drop_append_of_le_length (by simp), List.reverse_take]
      rw [e]; exact h.drop _
    | right =>
      have e : core (f.replace .right ((f.sideList .right).take ((f.sideList .right).length - j - 2)) a) =
          (core f).take (f.left.length + 1 + (f.right.length - j - 2)) := by
        simp only [core, SlotFrame.replace, SlotFrame.sideList]
        rw [List.take_append, List.take_of_length_le (l := f.left.reverse) (by rw [List.length_reverse]; omega), List.length_reverse,
          show f.left.length + 1 + (f.right.length - j - 2) - f.left.length = (f.right.length - j - 2) + 1 by omega,
          List.take_succ_cons]
      rw [e]; exact h.take _
  | face s k xs co =>
    change faceSlots f s k xs co = some f' at hi
    rw [P160.face_eq] at hi
    have hx := hn s k xs co rfl
    split_ifs at hi with h1 h2 h3 h4
    · simp only [Option.bind_eq_some_iff] at hi
      obtain ⟨a, -, hi⟩ := hi
      split_ifs at hi
      cases hi
      cases s with
      | left =>
        have e : core (f.replace .left (f.sideList .left).dropLast a) =
            (core f).drop (f.left.length - (f.left.length - 1)) := by
          simp only [core, SlotFrame.replace, SlotFrame.sideList]
          rw [List.drop_append_of_le_length (by simp), List.dropLast_eq_take, List.reverse_take]
        rw [e]; exact h.drop _
      | right =>
        have e : core (f.replace .right (f.sideList .right).dropLast a) =
            (core f).take (f.left.length + 1 + (f.right.length - 1)) := by
          simp only [core, SlotFrame.replace, SlotFrame.sideList]
          rw [List.take_append, List.take_of_length_le (by simp; omega), List.length_reverse,
            show f.left.length + 1 + (f.right.length - 1) - f.left.length = (f.right.length - 1) + 1 by omega,
            List.take_succ_cons, List.dropLast_eq_take]
        rw [e]; exact h.take _
    · simp only [Option.bind_eq_some_iff] at hi
      obtain ⟨a, -, hi⟩ := hi
      cases hi
      have hx' : ∀ g ∈ xs.dropLast, g ∉ R := fun g hg => hx g (List.mem_of_mem_dropLast hg)
      cases s with
      | left =>
        have e : core (f.replace .left (f.sideList .left ++ xs.dropLast) a) = xs.dropLast.reverse ++ core f ++ [] := by
          simp [core, SlotFrame.replace, SlotFrame.sideList]
        rw [e]; exact h.pad (fun g hg => hx' g (List.mem_reverse.1 hg)) (by simp)
      | right =>
        have e : core (f.replace .right (f.sideList .right ++ xs.dropLast) a) = [] ++ core f ++ xs.dropLast := by
          simp [core, SlotFrame.replace, SlotFrame.sideList]
        rw [e]; exact h.pad (by simp) hx'

/-- The slots of a bridge child. -/
theorem arc_bridge {R : List ℕ} {f : SlotFrame} (h : Arc R (core f)) (s : F14.Side) (j : ℕ) :
    Arc R (P799.bridgeList f s j) := by
  cases s with
  | left =>
    have e : P799.bridgeList f .left j = (core f).take (min j f.left.length) := by
      simp only [P799.bridgeList, SlotFrame.sideList, core]
      rw [List.take_append_of_le_length (by simp), List.reverse_drop]
      congr 1; omega
    rw [e]; exact h.take _
  | right =>
    have e : P799.bridgeList f .right j = (core f).drop (f.left.length + 1 + (f.right.length - j)) := by
      simp only [P799.bridgeList, SlotFrame.sideList, core]
      rw [List.drop_append, List.drop_eq_nil_of_le (as := f.left.reverse) (by rw [List.length_reverse]; omega), List.length_reverse,
        show f.left.length + 1 + (f.right.length - j) - f.left.length = (f.right.length - j) + 1 by omega]
      simp
    rw [e]; exact h.drop _

section trace
variable {k : ℕ} {x : FiniteSample k}

/-- What is kept by every step holds before every event. -/
theorem trace_keep {Q : PeelState (ST1.representative x.1.1) → Prop}
    (step : ∀ z a, Q z → IsPeelEvent x z a → Q a.after) (fuel : ℕ) : ∀ z, Q z → ∀ a ∈ peelTrace x fuel z,
      ∃ y, Q y ∧ IsPeelEvent x y a := by
  induction fuel with
  | zero => intro z _ a ha; simp [peelTrace] at ha
  | succ fuel ih =>
    intro z hz a ha
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at ha
    | some b =>
      have hb := nextPeel_some hn
      simp only [peelTrace, hn, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨z, hz, hb⟩
      · exact ih _ (step z b hz hb) a ha

/-- A state whose core shows the old rim in one piece. -/
def Whole (R : List ℕ) (z : PeelState (ST1.representative x.1.1)) : Prop :=
  P964.Rimmed (x := x) R z.disk ∧ Arc R (core z.frame)

theorem whole_step {R : List ℕ} (z : PeelState (ST1.representative x.1.1)) (a) (h : Whole R z)
    (ha : IsPeelEvent x z a) : Whole R a.after := by
  refine ⟨(P964.rimmed_event R z a h.1 ha).2, arc_slot h.2 ha.2.2.1 ?_⟩
  intro s m xs e hi g hg hR
  rcases a with ⟨step, inst, C, E⟩
  obtain ⟨hz, hZ, h1, h2, h3⟩ := ha
  dsimp only at hi
  subst hi
  cases step with
  | bridge => exact h3
  | face s' runs =>
    obtain ⟨-, -, hF, h4, -⟩ := h3
    obtain ⟨h5, h6⟩ := h4 g hg
    obtain ⟨-, -, -, e, -, -, hE, -⟩ := hF
    obtain ⟨b, -, hb⟩ := P964.boundary_slot h5
    dsimp only at hE hb
    rw [hE] at hb
    exact h6 (hb ▸ P964.slot_boundary (h.1 _ (hb ▸ hR)))

variable {c : FanCaller (ST1.representative x.1.1)}

/-- **The child of a continuation** shows the old rim in one piece. -/
theorem arc_child {R : List ℕ} (hv : CallerValid c) (hl : P659.Located c.disk) (hs : c.sourceIndex = 0)
    (hr : P964.Rimmed (x := x) R c.disk) (h : Arc R c.disk.boundary) {a} (ha : a ∈ callerTrace x c)
    (hf : (detachedCaller x c a).fresh = false) :
    P964.Rimmed (x := x) R a.child ∧ Arc R a.child.boundary := by
  cases ht : c.target x with
  | none => simp [callerTrace, ht] at ha
  | some t =>
    have H : Ready x c t := ⟨hv, hl, hs, ht⟩
    rw [H.trace] at ha
    have h0 : Whole (x := x) R ⟨c.disk, frameAt c.disk.boundary 0 (c.disk.boundary.idxOf t)⟩ := by
      refine ⟨hr, ?_⟩
      obtain ⟨u, U, t', W, e1, e2, -⟩ := split_at H.index_pos (List.idxOf_lt_length_iff.2 H.mem)
      have e3 : core (frameAt c.disk.boundary 0 (c.disk.boundary.idxOf t)) = c.disk.boundary.drop 1 := by
        rw [← e2, e1, frameAt_split]; simp [core]
      dsimp only
      rw [e3]; exact h.drop 1
    obtain ⟨y, hy, hya⟩ := trace_keep whole_step _ _ h0 a ha
    refine ⟨(P964.rimmed_event R y a hy.1 hya).1, ?_⟩
    cases hst : a.step with
    | face s runs => simp [detachedCaller, hst, freshCaller] at hf
    | bridge s j =>
      rw [P799.bridgeBoundaries_of _ x y a hya s j hst]
      exact arc_bridge hy.2 s j
end trace

end CriticalFK.P1825

import CriticalFK.P1893Tree
import CriticalFK.P1595Sep

/-! P1980: the labels of the slots of a caller, and how they change with a step. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1980
open I01 S03 S08 S48 P490 P656 P659 F14 P952 P1595 P1893

/-- Number of a slot on the rim of the birth, plus 1; 0 for a slot which is not eligible. -/
def lab {n : ℕ+} {M : ST1.Decorated n} (c : FanCaller M) (t : ℕ) : ℕ :=
  if t ∈ c.eligible then c.originalRim.idxOf t + 1 else 0

def mapF (f : ℕ → ℕ) (w : SlotFrame) : SlotFrame := ⟨f w.target, f w.active, w.left.map f, w.right.map f⟩

theorem mapF_lengths (f : ℕ → ℕ) (w : SlotFrame) : (mapF f w).lengths = w.lengths := by
  simp [mapF, SlotFrame.lengths]

theorem frameAt_map (f : ℕ → ℕ) (l : List ℕ) (s t : ℕ) (hl : 0 < l.length) :
    mapF f (frameAt l s t) = frameAt (l.map f) s t := by
  have key : ∀ i < l.length, f (((l.rotate (t % l.length))[i]?).getD 0) = (((l.map f).rotate (t % l.length))[i]?).getD 0 := by
    intro i hi
    rw [← List.map_rotate, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hi)]
    rfl
  simp only [mapF, frameAt, List.length_map, key 0 hl, key _ (Nat.mod_lt _ hl)]
  simp only [← List.map_rotate, List.map_reverse, List.map_drop, List.map_take]

theorem side_map (f : ℕ → ℕ) (b : SlotFrame) (s : Side) : (mapF f b).sideList s = (b.sideList s).map f := by cases s <;> rfl
theorem replace_map (f : ℕ → ℕ) (b : SlotFrame) (s : Side) (l : List ℕ) (a : ℕ) :
    mapF f (b.replace s l a) = (mapF f b).replace s (l.map f) (f a) := by cases s <;> rfl

theorem bridge_map (f : ℕ → ℕ) {b c : SlotFrame} {s : Side} {j q : ℕ} (h : bridgeSlots b s j q = some c) :
    mapF f c = survivor (mapF f b) (.bridge s j) := by
  rw [P160.bridge_eq] at h
  split_ifs at h with h1 h2
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with h3
  cases h
  rw [replace_map, survivor, side_map, List.length_map, List.getElem?_map, hu, List.map_take]
  rfl

theorem face_map (f : ℕ → ℕ) {b c : SlotFrame} {s : Side} {runs xs : List ℕ} {e : Bool} (h : faceSlots b s runs.length xs e = some c)
    (hx : ∀ t ∈ xs, f t = 0) : mapF f c = survivor (mapF f b) (.face s runs) := by
  rw [P160.face_eq] at h
  split_ifs at h with h1 h2 h3 h4
  · obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with h5
    cases h
    rw [replace_map, survivor, ite_eq_left h2, side_map, List.getLast?_map, hu, List.map_dropLast]
    rfl
  · obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hu
    have h5 : ys.length = runs.length - 2 := by have := h4.2.1; simp at this; omega
    have h6 : ys.map f = List.replicate (runs.length - 2) 0 := by
      rw [List.eq_replicate_iff]
      refine ⟨by simpa using h5, fun b hb => ?_⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hb
      exact hx t (by simp [ht])
    rw [replace_map, survivor, ite_eq_right h2, side_map, List.dropLast_concat, List.map_append, h6, hx u (by simp)]

variable {k : ℕ} {x : FiniteSample k}

/-- The frame after a step. -/
theorem event_map {z : PeelState (ST1.representative x.1.1)} {a : PeelEvent (ST1.representative x.1.1)}
    (ha : IsPeelEvent x z a) {e : List ℕ} (ho : P799.OldBoundary e z.disk) {f : ℕ → ℕ} (hf : ∀ t ∉ e, f t = 0) :
    mapF f a.after.frame = survivor (mapF f z.frame) a.step := by
  obtain ⟨hz, hZ, hs, hl, hm⟩ := id ha
  rcases a with ⟨step, inst, C, Z⟩
  dsimp only at hz hZ hs hl hm ⊢
  cases step with
  | bridge s j =>
    cases inst with
    | face => cases hm
    | bridge s' j' q =>
      obtain ⟨rfl, rfl, -⟩ := hm
      exact bridge_map f hs
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face s' m xs co =>
      obtain ⟨rfl, rfl, -, hx, -⟩ := hm
      refine face_map f hs fun t ht => hf t fun hte => ?_
      obtain ⟨h1, h2⟩ := hx t ht
      obtain ⟨i, -, d, -, hd⟩ := (boundary_mem _).1 h1
      obtain ⟨-, ⟨g, -, hg⟩⟩ := event_sub ha
      dsimp only at hg
      rw [hg d] at hd
      obtain ⟨i', hi'⟩ := ho (g d) (hd ▸ hte)
      obtain ⟨i'', hi'', hb''⟩ := (show Slot z.disk.filling.2 (g d) from ⟨i', hi'⟩).lt
      exact h2 ((boundary_mem _).2 ⟨i'', hi'', g d, hb'', hd⟩)

/-- The labels of a disk cut off by a bridge. -/
theorem child_map {z : PeelState (ST1.representative x.1.1)} {a : PeelEvent (ST1.representative x.1.1)}
    (ha : IsPeelEvent x z a) (f : ℕ → ℕ) {s j} (hs : a.step = .bridge s j) :
    a.child.boundary.map f = cutView (mapF f z.frame) s j := by
  rw [P799.bridgeBoundaries_of k x z a ha s j hs]
  cases s with
  | left => simp only [P799.bridgeList, SlotFrame.sideList, cutView, mapF, ← List.map_reverse, ← List.map_take, List.take_reverse]
  | right => simp only [P799.bridgeList, SlotFrame.sideList, cutView, mapF, List.map_drop, List.length_map]

/-- A trace moves the labelled frames as prescribed, and its disks have the prescribed labels. -/
theorem trace_map {e : List ℕ} {f : ℕ → ℕ} (hf : ∀ t ∉ e, f t = 0) (fuel : ℕ) :
    ∀ (z : PeelState (ST1.representative x.1.1)) (F : ℕ → SlotFrame) (w : List Step), P799.OldBoundary e z.disk → mapF f z.frame = F 0 →
    (∀ t a, w[t]? = some a → F (t+1) = survivor (F t) a) → ((peelTrace x fuel z).take w.length).map (·.step) = w →
    ∀ (i : ℕ) (a : PeelEvent (ST1.representative x.1.1)), ((peelTrace x fuel z).take w.length)[i]? = some a →
      ∀ s j, a.step = .bridge s j → a.child.boundary.map f = cutView (F i) s j := by
  induction fuel with
  | zero => intro z F w _ _ _ _ i a ha; simp [peelTrace] at ha
  | succ fuel ih =>
    intro z F w ho h0 hw hs i a ha s j hj
    cases w with
    | nil => simp at ha
    | cons b w =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at ha
    | some c =>
      simp only [peelTrace, hn, List.length_cons, List.take_succ_cons, List.map_cons, List.cons.injEq] at ha hs
      have hc := nextPeel_some hn
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        subst ha
        rw [child_map hc f hj, h0]
      | succ i =>
        simp only [List.getElem?_cons_succ] at ha
        refine ih c.after (fun t => F (t+1)) w (P799.oldBoundary_after hc ho) ?_ (fun t a ht => hw (t+1) a (by simpa using ht)) hs.2 i a ha s j hj
        rw [event_map hc ho hf, hs.1, h0]
        exact (hw 0 b rfl).symm

end CriticalFK.P1980

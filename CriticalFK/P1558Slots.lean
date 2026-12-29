import CriticalFK.P1291Events
import CriticalFK.P799Defs
import CriticalFK.P1230Slots
import CriticalFK.P1343Keep

/-! P1558: one step of the peeling in ONE disk, seen from a second target `g`. Either `g` stays
with the survivor (`stay_event`), or it goes into the disk detached by a bridge (`switch_event`). -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1558
open I01 S03 S08 P656 P659 P1291

variable {k : ℕ} {x : FiniteSample k}

theorem mem_slots {f : SlotFrame} {g : ℕ} :
    g ∈ f.slots ↔ g = f.target ∨ g = f.active ∨ g ∈ f.left ∨ g ∈ f.right := by
  simp [SlotFrame.slots]; tauto

theorem mem_boundary_slots {z : PeelState (ST1.representative x.1.1)} (hz : z.Valid) {g : ℕ} :
    g ∈ z.disk.boundary ↔ g ∈ z.frame.slots := by
  obtain ⟨i, hi⟩ := hz.2.2
  rw [← List.mem_rotate (n := i), ← hi, List.mem_reverse]

/-- Every other slot is a second target. -/
theorem fork_exists {f : SlotFrame} {g : ℕ} (hg : g ∈ f.slots) (ha : g ≠ f.active)
    (ht : g ≠ f.target) : ∃ (s : F14.Side) (h : ℕ) (f' : SlotFrame), Fork s h f f' ∧ f'.target = g := by
  have h : ∃ s : F14.Side, g ∈ f.sideList s := by
    rcases mem_slots.1 hg with h | h | h | h
    · exact absurd h ht
    · exact absurd h ha
    · exact ⟨.left, h⟩
    · exact ⟨.right, h⟩
  obtain ⟨s, hs⟩ := h
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hs
  cases s
  · exact ⟨.left, m, ⟨g, f.active, f.left.drop (m + 1), (f.left.take m).reverse ++ f.target :: f.right⟩,
      ⟨rfl, hm, rfl, rfl⟩, rfl⟩
  · exact ⟨.right, m, ⟨g, f.active, (f.right.take m).reverse ++ f.target :: f.left, f.right.drop (m + 1)⟩,
      ⟨rfl, hm, rfl, rfl⟩, rfl⟩

/-- Active slot and target determine the frame. -/
theorem frame_unique {z z' : PeelState (ST1.representative x.1.1)} (hz : z.Valid) (hz' : z'.Valid)
    (hb : z.disk.boundary = z'.disk.boundary) (ha : z.frame.active = z'.frame.active)
    (ht : z.frame.target = z'.frame.target) : z.frame = z'.frame := by
  obtain ⟨i, hi⟩ := valid_frameRim hz
  obtain ⟨j, hj⟩ := valid_frameRim hz'
  have hn := boundary_nodup _ hz'.1
  have hr : frameRim z.frame = frameRim z'.frame := by
    rw [← hi, ← hj, hb]
    apply rotate_eq_of_first hn
    · rw [boundary_length, valid_perimeter hz']; simp [SideLengths.perimeter]
    · rw [hj, ← hb, hi]; simp [frameRim, ha]
  have hidx (f : SlotFrame) (h : (frameRim f).Nodup) : (frameRim f).idxOf f.target = f.left.length + 1 := by
    have hl : f.left.length + 1 < (frameRim f).length := by simp [frameRim]
    have := h.idxOf_getElem _ hl
    rwa [show (frameRim f)[f.left.length + 1] = f.target by simp [frameRim]] at this
  have h1 : (frameRim z'.frame).Nodup := hj ▸ List.nodup_rotate.2 hn
  have hl : z.frame.left.length = z'.frame.left.length := by
    have e1 := hidx _ (hr ▸ h1); have e2 := hidx _ h1
    rw [hr, ht, e2] at e1; omega
  rw [← frameAt_frameRim z.frame, ← frameAt_frameRim z'.frame, hr, hl]

/-- After one step a slot which stays is not beyond the end of its side. -/
theorem stay_height {s h f g f' inst} (H : Fork s h f g) (hf : f.Valid) (hf' : f'.Valid)
    (hi : applySlot f inst = some f') (hg : g.target ∈ f'.slots) (hga : g.target ≠ f'.active) :
    h < (f'.sideList s).length := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := side_nodup hf s
  have hm : g.target ∈ f.sideList s := List.mem_of_getElem? H.target
  have ht : g.target ≠ f'.target := by rw [applySlot_target hi]; exact fun e => n3 (e ▸ hm)
  have hs : g.target ∈ f'.sideList s ∨ g.target ∈ f'.sideList s.other := by
    rcases mem_slots.1 hg with h | h | h | h
    · exact absurd h ht
    · exact absurd h hga
    · cases s; exacts [.inl h, .inr h]
    · cases s; exacts [.inr h, .inl h]
  by_contra hh
  push Not at hh
  have hlt := H.lt
  have huniq {i : ℕ} (hi : (f.sideList s)[i]? = some g.target) : i = h := by
    obtain ⟨p1, q1⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨p2, q2⟩ := List.getElem?_eq_some_iff.1 H.target
    exact n1.getElem_inj_iff.1 (q1.trans q2.symm)
  cases inst with
  | bridge s' j p =>
    change bridgeSlots f s' j p = some f' at hi
    rw [P160.bridge_eq, ite_eq_right n5] at hi
    split_ifs at hi with h2
    simp only [Option.bind_eq_some_iff] at hi
    obtain ⟨d, hd, a, ha, hi⟩ := hi
    split_ifs at hi with h3
    cases hi
    rcases side_cases s s' with rfl | rfl
    · rw [replace_same] at hh hs
      rw [replace_other] at hs
      rcases hs with hs | hs
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hs
        have hil := (List.getElem?_eq_some_iff.1 hi).1
        rw [List.getElem?_take_of_lt (by simp at hil; omega)] at hi
        have := huniq hi; omega
      · exact n4 _ hm hs
    · rw [replace_other'] at hh; omega
  | face s' m xs co =>
    change faceSlots f s' m xs co = some f' at hi
    rw [P160.face_eq, ite_eq_right n5] at hi
    split_ifs at hi with h1 h2 h3
    · obtain ⟨a, ha, hi⟩ := Option.bind_eq_some_iff.1 hi
      split_ifs at hi with h4
      cases hi
      rcases side_cases s s' with rfl | rfl
      · rw [replace_same] at hh hs
        rw [replace_other] at hs
        rcases hs with hs | hs
        · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hs
          have hil := (List.getElem?_eq_some_iff.1 hi).1
          rw [List.dropLast_eq_take, List.getElem?_take_of_lt (by simp at hil; omega)] at hi
          have := huniq hi; omega
        · exact n4 _ hm hs
      · rw [replace_other'] at hh; omega
    · obtain ⟨a, ha, hi⟩ := Option.bind_eq_some_iff.1 hi
      cases hi
      rcases side_cases s s' with rfl | rfl
      · rw [replace_same, List.length_append] at hh; omega
      · rw [replace_other'] at hh; omega

/-- **The second target stays with the survivor**: the same step, the same child. -/
theorem stay_event {z : PeelState (ST1.representative x.1.1)} {a} (ha : IsPeelEvent x z a) {g : ℕ}
    (h0 : g ∈ z.disk.boundary) (h0' : g ≠ z.frame.active) (h1 : g ∈ a.after.disk.boundary)
    (h1' : g ≠ a.after.frame.active) : ∃ f f' : SlotFrame, f.target = g ∧ f.active = z.frame.active ∧
      f'.active = a.after.frame.active ∧
      IsPeelEvent x ⟨z.disk, f⟩ ⟨a.step, a.instruction, a.child, ⟨a.after.disk, f'⟩⟩ := by
  by_cases ht : g = z.frame.target
  · exact ⟨z.frame, a.after.frame, ht.symm, rfl, rfl, ha⟩
  obtain ⟨s, h, f, H, rfl⟩ := fork_exists ((mem_boundary_slots ha.1).1 h0) h0' ht
  obtain ⟨f', hf', H'⟩ := fork_event H ha
    (stay_height H ha.1.2.1 ha.2.1.2.1 ha.2.2.1 ((mem_boundary_slots ha.2.1).1 h1) h1')
  exact ⟨f, f', rfl, H.active, H'.active, hf'⟩

end CriticalFK.P1558

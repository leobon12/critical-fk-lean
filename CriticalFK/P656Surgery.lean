import CriticalFK.P656Initial
import CriticalFK.P160Slots

/-! P656: the list forms of admissible slot surgeries. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S08 F14

theorem split_two (l : List ℕ) {j : ℕ} (hj : j+2 ≤ l.length) :
    ∃ u a p v, l = u ++ a :: p :: v ∧ v.length = j := by
  let u := l.take (l.length-j-2)
  have hl : (l.drop (l.length-j-2)).length = j+2 := by simp only [List.length_drop]; omega
  have he : l = u ++ l.drop (l.length-j-2) := (List.take_append_drop _ _).symm
  generalize ht : l.drop (l.length-j-2) = t at hl he
  cases t with
  | nil => simp at hl
  | cons a t =>
    cases t with
    | nil => simp at hl
    | cons p v => exact ⟨u, a, p, v, he, by simp only [List.length_cons] at hl; omega⟩

theorem frame_separate {b : SlotFrame} (hb : b.Valid) :
    b.active ≠ b.target ∧ b.target ∉ b.left ∧ b.target ∉ b.right := by
  have h := (List.nodup_cons.mp hb).1
  simp only [SlotFrame.slots, List.mem_append, List.mem_reverse, List.mem_singleton] at h
  tauto

theorem bridge_slot_left {b : SlotFrame} (hb : b.Valid) {u v : List ℕ} {a p : ℕ}
    (he : b.left = u ++ a :: p :: v) :
    applySlot b (.bridge .left v.length p) = some ⟨b.target, a, u, b.right⟩ := by
  have hs := frame_separate hb
  have ha : a ≠ b.target := by intro h; apply hs.2.1; rw [he, ← h]; simp
  have hp : p ≠ b.target := by intro h; apply hs.2.1; rw [he, ← h]; simp
  have hl : b.left.length-v.length-2 = u.length := by rw [he]; simp; omega
  have hl' : b.left.length-v.length-1 = u.length+1 := by rw [he]; simp; omega
  have hbound : v.length+2 ≤ b.left.length := by rw [he]; simp
  change bridgeSlots b .left v.length p = _
  rw [P160.bridge_eq]
  simp only [SlotFrame.sideList, hs.1, hbound, ite_false, ite_true, hl, hl']
  simp [he, hp, ha, SlotFrame.replace]

theorem bridge_slot_right {b : SlotFrame} (hb : b.Valid) {u v : List ℕ} {a p : ℕ}
    (he : b.right = u ++ a :: p :: v) :
    applySlot b (.bridge .right v.length p) = some ⟨b.target, a, b.left, u⟩ := by
  have h := bridge_slot_left (P160.swap_valid.2 hb) (show (P160.swap b).left = _ from he)
  change bridgeSlots (P160.swap b) .left _ _ = _ at h
  rw [P160.bridge_swap] at h
  cases heq : bridgeSlots b .right v.length p with
  | none => simp [heq] at h
  | some c =>
    have hh : P160.swap c = ⟨b.target, a, u, b.left⟩ := by simpa [heq, P160.swap] using h
    have hc := congrArg P160.swap hh
    have : c = ⟨b.target, a, b.left, u⟩ := hc
    exact heq.trans (congrArg some this)

theorem face_slot_left_one {b : SlotFrame} (hb : b.Valid) {u : List ℕ} {a : ℕ}
    (he : b.left = u ++ [a]) :
    applySlot b (.face .left 1 [] true) = some ⟨b.target, a, u, b.right⟩ := by
  have hs := frame_separate hb
  have ha : a ≠ b.target := by intro h; apply hs.2.1; rw [he, ← h]; simp
  change faceSlots b .left 1 [] true = _
  rw [P160.face_eq]
  simp [SlotFrame.sideList, hs.1, he, ha, SlotFrame.replace]

theorem face_slot_right_one {b : SlotFrame} (hb : b.Valid) {u : List ℕ} {a : ℕ}
    (he : b.right = u ++ [a]) :
    applySlot b (.face .right 1 [] true) = some ⟨b.target, a, b.left, u⟩ := by
  have hs := frame_separate hb
  have ha : a ≠ b.target := by intro h; apply hs.2.2; rw [he, ← h]; simp
  change faceSlots b .right 1 [] true = _
  rw [P160.face_eq]
  simp [SlotFrame.sideList, hs.1, he, ha, SlotFrame.replace]

theorem face_slot_left_grow {b : SlotFrame} (hb : b.Valid) (u : List ℕ) (a : ℕ)
    (ht : b.target ∉ u ++ [a]) (coincide : Bool) :
    applySlot b (.face .left (u.length+2) (u++[a]) coincide) =
      some ⟨b.target, a, b.left++u, b.right⟩ := by
  change faceSlots b .left _ _ _ = _
  rw [P160.face_eq]
  simp [SlotFrame.sideList, (frame_separate hb).1, ht, SlotFrame.replace]

theorem face_slot_right_grow {b : SlotFrame} (hb : b.Valid) (u : List ℕ) (a : ℕ)
    (ht : b.target ∉ u ++ [a]) (coincide : Bool) :
    applySlot b (.face .right (u.length+2) (u++[a]) coincide) =
      some ⟨b.target, a, b.left, b.right++u⟩ := by
  change faceSlots b .right _ _ _ = _
  rw [P160.face_eq]
  simp [SlotFrame.sideList, (frame_separate hb).1, ht, SlotFrame.replace]

theorem rotate_snoc (l : List ℕ) (a : ℕ) : (l++[a]).rotate l.length = a::l := by
  rw [List.rotate_append_length_eq]; rfl

theorem slots_of_rim {b : SlotFrame} :
    b.slots.reverse = (frameRim b).rotate (b.left.length+2) := by
  rw [slots_reverse, List.rotate_eq_drop_append_take (by
    simp [frameRim, Nat.add_comm, Nat.add_left_comm])]
  simp [frameRim, List.take_add, List.drop_append, List.append_assoc]

end CriticalFK.P656

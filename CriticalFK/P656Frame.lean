import CriticalFK.P656Boundary
import CriticalFK.P480Reroot

/-! P656: the cyclic boundary of a slot frame, rooted at its active dart. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03 S08 S48

def frameRim (b : SlotFrame) : List ℕ :=
  b.active :: (b.left.reverse ++ b.target :: b.right)

theorem frameRim_length (b : SlotFrame) : (frameRim b).length = b.lengths.perimeter := by
  simp [frameRim, SlotFrame.lengths, SideLengths.perimeter]
  omega

theorem slots_reverse (b : SlotFrame) :
    b.slots.reverse = b.right ++ [b.active] ++ b.left.reverse ++ [b.target] := by
  simp [SlotFrame.slots, List.reverse_append, List.append_assoc]

theorem frameRim_rotate (b : SlotFrame) :
    b.slots.reverse.rotate b.right.length = frameRim b := by
  rw [slots_reverse, List.rotate_eq_drop_append_take (by simp)]
  simp [frameRim, List.append_assoc]

theorem frameAt_frameRim (b : SlotFrame) :
    frameAt (frameRim b) 0 (b.left.length + 1) = b := by
  have hlen : (frameRim b).length = b.left.length + b.right.length + 2 := by
    rw [frameRim_length]; rfl
  have hmod : (b.left.length + 1) % (frameRim b).length = b.left.length + 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hs : (0 + (frameRim b).length - b.left.length - 1) % (frameRim b).length =
      b.right.length + 1 := by
    rw [show 0 + (frameRim b).length - b.left.length - 1 = b.right.length + 1 by omega]
    exact Nat.mod_eq_of_lt (by omega)
  have hrot : (frameRim b).rotate (b.left.length + 1) =
      b.target :: (b.right ++ b.active :: b.left.reverse) := by
    rw [List.rotate_eq_drop_append_take (by omega)]
    simp [frameRim, List.take_add, List.append_assoc]
  simp only [frameAt, hmod, Nat.sub_add_eq, hs, hrot]
  simp

theorem valid_perimeter {n : ℕ+} {M : ST1.Decorated n} {z : PeelState M}
    (h : z.Valid) : z.disk.filling.1 = z.frame.lengths.perimeter := by
  obtain ⟨_, _, i, hi⟩ := h
  have hl := congrArg List.length hi
  simpa [SlotFrame.slots, boundary_length, SlotFrame.lengths, SideLengths.perimeter,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl.symm

theorem valid_frameRim {n : ℕ+} {M : ST1.Decorated n} {z : PeelState M}
    (h : z.Valid) : ∃ i, z.disk.boundary.rotate i = frameRim z.frame := by
  obtain ⟨_, _, i, hi⟩ := h
  refine ⟨i + z.frame.right.length, ?_⟩
  rw [← List.rotate_rotate, ← hi, frameRim_rotate]

theorem frameAt_active (l : List ℕ) {s t : ℕ} (hs : s < l.length) :
    (frameAt l s t).active = l[s]?.getD 0 := by
  have hp : 0 < l.length := by omega
  have ht := Nat.mod_lt t hp
  have hr := Nat.mod_lt (s + l.length - t % l.length) hp
  have he : ((s + l.length - t % l.length) % l.length + t % l.length) % l.length = s := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
      Nat.mod_eq_of_lt hs]
  simp only [frameAt]
  rw [List.getElem?_rotate hr, he]

theorem frameAt_target (l : List ℕ) {s t : ℕ} (ht : t < l.length) :
    (frameAt l s t).target = l[t]?.getD 0 := by
  simp only [frameAt]
  rw [List.getElem?_rotate (by omega), Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ht]

end CriticalFK.P656

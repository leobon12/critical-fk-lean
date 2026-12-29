import CriticalFK.P656Root
import CriticalFK.P490Disk
import CriticalFK.P160Slots

/-! P656: identify a pointed frame by its target occurrence. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03 S08 S48

variable {n : ℕ+} {M : ST1.Decorated n}

theorem rotate_eq_of_get {l : List ℕ} (hl : l.Nodup) {i j m : ℕ}
    (hm : m < l.length) (h : (l.rotate i)[m]? = (l.rotate j)[m]?) :
    l.rotate i = l.rotate j := by
  rw [List.getElem?_rotate hm, List.getElem?_rotate hm] at h
  have hp : 0 < l.length := by omega
  have hi := Nat.mod_lt (m+i) hp
  have hj := Nat.mod_lt (m+j) hp
  have he : (m+i) % l.length = (m+j) % l.length := by
    simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.some.injEq, hl.getElem_inj_iff] using h
  have hh : i % l.length = j % l.length := Nat.ModEq.add_left_cancel' m he
  rw [← List.rotate_mod l i, ← List.rotate_mod l j, hh]

theorem frameRim_target (b : SlotFrame) :
    (frameRim b)[b.left.length+1]? = some b.target := by
  simp [frameRim]

theorem Rooted.target {z : PeelState M} {E : Filling} {r}
    (hz : z.Valid) (hr : Rooted z E r) :
    P490.At E (fun a => sideNumber (z.disk.dart (r a))) (z.frame.left.length+1) z.frame.target := by
  have hp : z.frame.left.length+1 < E.1 := by
    rw [hr.per, valid_perimeter hz]
    simp [SlotFrame.lengths, SideLengths.perimeter]
  obtain ⟨a, ha⟩ := P487.bd_exists E.2 (by omega) (z.frame.left.length+1)
  refine ⟨a, ha, ?_⟩
  have h := boundary_get_eq (atRoot z.disk E r) hp ha
  rw [hr.rim hz, frameRim_target] at h
  exact (Option.some.inj h).symm

theorem rooted_of_target {z : PeelState M} {E : Filling} {r} {i : ℕ}
    (hz : z.Valid) (hr : S48.IsReroot E z.disk.filling i r)
    (ht : P490.At E (fun a => sideNumber (z.disk.dart (r a)))
      (z.frame.left.length+1) z.frame.target) : Rooted z E r := by
  refine ⟨⟨i, hr⟩, ?_⟩
  obtain ⟨j, hj⟩ := valid_frameRim hz
  have hm : z.frame.left.length+1 < E.1 := by
    rw [hr.1, valid_perimeter hz]
    simp [SlotFrame.lengths, SideLengths.perimeter]
  have hm' : z.frame.left.length+1 < z.disk.boundary.length := by
    rw [boundary_length, ← hr.1]; exact hm
  have he : z.disk.boundary.rotate i = z.disk.boundary.rotate j := by
    apply rotate_eq_of_get (boundary_nodup _ hz.1) hm'
    rw [← atRoot_boundary _ hr, hj]
    obtain ⟨a, ha, hlabel⟩ := ht
    rw [boundary_get_eq (atRoot z.disk E r) hm ha, frameRim_target]
    exact congrArg some hlabel
  rw [atRoot_boundary _ hr, he, hj]
  rfl

theorem applySlot_target {b c : SlotFrame} {a : SlotInstruction}
    (h : applySlot b a = some c) : c.target = b.target := by
  cases a with
  | bridge s j paired =>
    change bridgeSlots b s j paired = some c at h
    rw [P160.bridge_eq] at h
    split_ifs at h with h0 h1
    all_goals simp only [Option.bind_eq_some_iff] at h
    all_goals obtain ⟨v, hv, u, hu, h⟩ := h
    all_goals try split_ifs at h
    all_goals cases h
    all_goals cases s <;> rfl
  | face s k xs coin =>
    change faceSlots b s k xs coin = some c at h
    rw [P160.face_eq] at h
    split_ifs at h with h0 h1 h2 h3
    all_goals simp only [Option.bind_eq_some_iff] at h
    all_goals obtain ⟨v, hv, h⟩ := h
    all_goals try split_ifs at h
    all_goals cases h
    all_goals cases s <;> rfl

end CriticalFK.P656

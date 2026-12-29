import CriticalFK.P2185Sits
import CriticalFK.P1674Limit
import CriticalFK.P1649Slice

/-! P2234, one finite map: a new slot of the caller just after a face step lies over the outer base of the ring with the number (distance of the slot from the top of the side), plus 1 on the left side. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2234
open I01 S08 P965 P872

variable {x : PalmSample} {n : S12.Address} {i : ℕ} {z : PeelState (ST1.representative x.2.1.1.1)} {e : PeelEvent (ST1.representative x.2.1.1.1)} {s : F14.Side} {runs : List ℕ}

/-- **A new slot and its outer base.** The slot has the height g, the side has the length `L` after the step. -/
theorem ring_slot (hz : mosaicState x n i = some z) (he : (mosaicTrace x n)[i]? = some e) (hs : e.step = .face s runs) (hN : 2 ≤ runs.length) {g v : ℕ}
    (hv : (e.after.frame.sideList s)[g]? = some v) (hy : (e.after.frame.sideList s).length + 2 ≤ g + runs.length) :
    ∃ o, o < runs.length ∧ o + g = (e.after.frame.sideList s).length + (if s = .left then 1 else 0) ∧ P1312.Lies _ ((facePanel x.2.1 z e).slice o (o + 1)) v := by
  obtain ⟨c, hc⟩ := P1312.caller_of_state (Option.isSome_iff_exists.2 ⟨z, hz⟩)
  obtain ⟨z', hz', hpe, hx, -⟩ := step_data hc he
  cases hz.symm.trans hz'
  have hw := hpe.2.1
  obtain ⟨⟨ρ, hρ, H⟩, -, hact⟩ := P1646.face_places x n i z e s runs hz he hs
  obtain ⟨-, f1, -⟩ := P1647.face_eats hc (by have := (List.getElem?_eq_some_iff.1 he).1; omega) hz he hs hN
  have hg := (List.getElem?_eq_some_iff.1 hv).1
  have hB : e.after.disk.boundary.length = e.after.frame.left.length + e.after.frame.right.length + 2 := by
    obtain ⟨-, -, k, hr⟩ := hw
    have := congrArg List.length hr
    simp only [SlotFrame.slots, List.length_reverse, List.length_cons, List.length_append, List.length_rotate, List.length_nil] at this
    omega
  have hB' : runs.length ≤ e.after.disk.boundary.length := by cases s <;> simp only [SlotFrame.sideList] at f1 <;> omega
  have hα : e.after.disk.boundary[if s = .left then 0 else runs.length - 2]? = some e.after.frame.active := by
    have hl : (if s = .left then 0 else runs.length - 2) < e.after.disk.boundary.length := by split_ifs <;> omega
    rw [hact hN, List.getElem?_eq_getElem hl]; rfl
  obtain ⟨p, hp, hp'⟩ := (P1648.slot_place hw hα).2.1 s g v hv
  have hpl := (List.getElem?_eq_some_iff.1 hp).1
  have key : ∀ o r, o < runs.length → r = (if s = .left then o else runs.length - 1 - o) → r = p + 1 → P1312.Lies _ ((facePanel x.2.1 z e).slice o (o + 1)) v := by
    intro o r ho hr hrp
    have h1 := (H o (o + 1) (Nat.le_succ o) ho).1
    have h2 : v ∈ ((facePanel x.2.1 z e).interface o (o + 1) true).map Prod.fst := by
      rw [h1]
      have h3 : (if s = .left then List.range' o (o + 1 - o) else List.range' (runs.length - (o + 1)) (o + 1 - o)) = [r] := by
        rw [Nat.add_sub_cancel_left]
        split_ifs at hr ⊢ <;> simp <;> omega
      rw [h3, hrp]
      simp [hp]
    obtain ⟨a, ha, ha'⟩ := List.mem_map.1 h2
    obtain ⟨k, k1, k2, k3⟩ := P1312.interface_mem ha
    rw [ha'] at k3
    exact P1312.panel_label hx k1 k2 k3
  cases s with
  | left =>
    simp only [P1648.sg, ite_true, SlotFrame.sideList] at *
    refine ⟨e.after.frame.left.length - g + 1, by omega, by omega, key _ _ (by omega) rfl (by omega)⟩
  | right =>
    simp only [P1648.sg, reduceCtorEq, ite_false, SlotFrame.sideList] at *
    refine ⟨e.after.frame.right.length - g, by omega, by omega, key _ _ (by omega) rfl (by omega)⟩

end CriticalFK.P2234
#print axioms CriticalFK.P2234.ring_slot

import CriticalFK.P1312Ports

/-! P1312: the interfaces of a sweep lie in its cell. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1312
open I01 S03 ST1 P872

variable {x : PalmSample}

theorem sweep_piece {p : MosaicPiece x} {n : S12.Address} {t u : MosaicTime} {l r : ℕ}
    (hq : p.request = .sweep n t u) (hb : p.before = mosaicState x n l)
    (ha : p.after = mosaicState x n r) (he : p.events = ((mosaicTrace x n).drop l).take (r - l))
    (hlr : l < r) (hlen : p.events.length = r - l) (hs : p.before.isSome) (hs' : p.after.isSome)
    {L} (hL : L ∈ p.outputs ∨ L ∈ p.inputs) {a} (haL : a ∈ L) : Lies _ p.cell a.1 := by
  have hr : r ≤ (mosaicTrace x n).length := by
    rw [he] at hlen
    simp only [List.length_take, List.length_drop] at hlen
    omega
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs'
  have hz' := hb.symm.trans hz
  have hw' := ha.symm.trans hw
  obtain ⟨c, hc⟩ := caller_of_state (x := x) (n := n) (l := l) (by rw [hz']; rfl)
  -- a label on one of the two boundaries only
  have key : ¬ (a.1 ∈ z.disk.boundary ↔ a.1 ∈ w.disk.boundary) := by
    have hzp : 0 < z.disk.filling.1 := by
      obtain ⟨z1, h1, hv, -⟩ := step_data hc
        (List.getElem?_eq_getElem (show l < (mosaicTrace x n).length by omega))
      cases hz'.symm.trans h1
      exact P874.valid_pos hv.1
    have hwp : 0 < w.disk.filling.1 := by
      obtain ⟨z1, h1, hv, -, -, h2⟩ := step_data hc
        (List.getElem?_eq_getElem (show r - 1 < (mosaicTrace x n).length by omega))
      rw [show r - 1 + 1 = r by omega] at h2
      cases hw'.symm.trans h2
      exact P874.valid_pos hv.2.1
    simp only [MosaicPiece.outputs, MosaicPiece.inputs, hq, hz, hw] at hL
    rcases hL with hL | hL
    · obtain ⟨h1, h2⟩ := fresh_mem hL haL
      exact fun h => h1 (h.mpr (frame_boundary hc hw' hwp h2))
    · obtain ⟨h1, h2⟩ := fresh_mem hL haL
      exact fun h => h1 (h.mp (frame_boundary hc hz' hzp h2))
  obtain ⟨j, h1, h2, z1, e, hz1, he1, hj⟩ := sweep_label hc (r - l) hz'
    (by rw [show l + (r - l) = r by omega]; exact hw') (by omega) key
  have hget : p.events[j - l]? = some e := by
    rw [he, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop,
      show l + (j - l) = j by omega, he1]
  have hbef : p.eventBefore (j - l) = some z1 := by
    unfold MosaicPiece.eventBefore
    split_ifs with h0
    · rw [hb, ← hz1]; congr 1; omega
    · have h3 : p.events[j - l - 1]? = (mosaicTrace x n)[j - 1]? := by
        rw [he, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop]
        congr 1; omega
      rw [h3, ← hz1, P874.requestState_eq hc]
      unfold P874.stateAt
      rw [ite_eq_right (by omega)]
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp hget
  refine hj.mono ?_
  have hcell : p.cell = ⋃ i : Fin p.events.length, p.events[i].child.cell ∪
      ((p.eventBefore i).map (fun z => exposedOperation x.2.1 z p.events[i])).getD ∅ := by
    unfold MosaicPiece.cell; rw [hq]
  rw [hcell]
  intro y hy
  refine mem_iUnion.mpr ⟨⟨j - l, h3⟩, ?_⟩
  simp only [Fin.getElem_fin, h4, hbef, Option.map_some, Option.getD_some]
  exact hy

end CriticalFK.P1312

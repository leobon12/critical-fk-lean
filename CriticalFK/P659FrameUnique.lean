import CriticalFK.P659Relabel

/-! P659: a target and the two lengths determine a frame on a fixed boundary. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01 S03 S08 S48 P656

theorem frameRim_target (b : SlotFrame) :
    ((frameRim b).rotate (b.left.length+1))[0]?=some b.target := by
  have hp : b.left.length+1<(frameRim b).length := by
    simp [frameRim]
  rw [List.getElem?_rotate (by omega),Nat.zero_add,Nat.mod_eq_of_lt hp]
  simp [frameRim]

theorem frame_unique {l : List ℕ} (hn : l.Nodup) {b c : SlotFrame}
    (hb : ∃ i, l.rotate i=frameRim b) (hc : ∃ i, l.rotate i=frameRim c)
    (ht : b.target=c.target) (hl : b.lengths=c.lengths) : b=c := by
  have hlen : b.left.length=c.left.length := congrArg SideLengths.left hl
  obtain ⟨i,hi⟩ := hb
  obtain ⟨j,hj⟩ := hc
  have hp : 0<l.length := by
    have he := congrArg List.length hi
    simp only [List.length_rotate,frameRim_length] at he
    rw [he]; simp [SideLengths.perimeter]
  have hh : (l.rotate (i+(b.left.length+1)))[0]?=
      (l.rotate (j+(b.left.length+1)))[0]? := by
    rw [← List.rotate_rotate l i (b.left.length+1),← List.rotate_rotate l j (b.left.length+1),hi,hj,frameRim_target,
      hlen,frameRim_target,ht]
  have he := rotate_eq_of_first hn hp hh
  rw [← List.rotate_rotate l i (b.left.length+1),← List.rotate_rotate l j (b.left.length+1)] at he
  have he' := List.rotate_injective (b.left.length+1) he
  apply frame_eq_of_rim hlen
  exact hi.symm.trans (he'.trans hj)

theorem valid_frame_transport {n m : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated m}
    {z : PeelState M} {z' : PeelState N} (hz : z.Valid) (hz' : z'.Valid)
    (φ : Equiv.Perm ℕ) (hb : z'.disk.boundary=z.disk.boundary.map φ)
    (ht : z'.frame.target=φ z.frame.target) (hl : z'.frame.lengths=z.frame.lengths) :
    z'.frame=frameMap φ z.frame := by
  apply frame_unique (boundary_nodup z'.disk hz'.1) (valid_frameRim hz')
  · obtain ⟨i,hi⟩ := valid_frameRim hz
    refine ⟨i,?_⟩
    rw [hb,← List.map_rotate,hi,frameMap_rim]
  · exact ht
  · rw [frameMap_lengths]; exact hl

#print axioms valid_frame_transport
end CriticalFK.P659

import CriticalFK.P1950Read
import CriticalFK.P220Corr
import CriticalFK.P2081Side

/-! P2176, part 1: **the colour of a positive disk is read from a piece of its rim.** Two samples show the same loops in U; two positive disks, one of each, have the same closed cell in an open O ⊆ U, and the rim meets O.
Then a small arc of the rim in O lies on one wall of both fields, with the same level and the same left side; so both disks are the same side of this wall (`colour_piece`). The disks need not lie in U (`P1950.colour_local` asks this). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2176
open I01 S10

theorem colour_piece {U : Window} {s s' : FieldInput} (h : P1950.Reads s) (h' : P1950.Reads s') (hl : SameLocalWalls (onSphere U) (walls false s.2.1) (walls false s'.2.1))
    {O : Set Sph} (hO : IsOpen O) (hOU : O ⊆ onSphere U) {a a' : S12.Address} {p p'} (hp : P598.nodeAt s.1 a = some p) (hp' : P598.nodeAt s'.1 a' = some p')
    (h1 : p.2.1 = true) (h1' : p'.2.1 = true) (e : P598.core .marks s.1 a ∩ O = P598.core .marks s'.1 a' ∩ O) (hm : (frontier (P598.core .marks s.1 a) ∩ O).Nonempty) :
    P598.blueAt s.1 a = P598.blueAt s'.1 a' := by
  obtain ⟨W,t,a1,a2,a3⟩ := h.disk a p hp h1
  obtain ⟨W',t',b1,b2,b3⟩ := h'.disk a' p' hp' h1'
  have hv := P202.valid_of h.valid a1
  have hv' := P202.valid_of h'.valid b1
  have ef : frontier (P598.core .marks s.1 a) ∩ O = frontier (P598.core .marks s'.1 a') ∩ O := by
    rw [← frontier_inter_open_inter hO, e, frontier_inter_open_inter hO]
  have f1 : frontier (P598.core .marks s.1 a) = W.loop.trace := by rw [a2]; exact P2081.frontier_closed hv t
  have f2 : frontier (P598.core .marks s'.1 a') = W'.loop.trace := by rw [b2]; exact P2081.frontier_closed hv' t'
  rw [f1, f2] at ef
  rw [f1] at hm
  obtain ⟨z,z1,z2⟩ := hm
  obtain ⟨c,c1,-,c3⟩ := P220.small_portion hv.1 z1 hO z2
  have hsub := IGBlueprint.Lib.N7_3Base.curve_openTrace_subset_trace c
  have hc : LocalPortion (onSphere U) (walls false s.2.1) c W.level W.left :=
    ⟨c1,fun y hy => hOU (c3 (hsub hy)).2,W,a1,fun y hy => (c3 hy).1,rfl,fun y hy => ⟨onSphere U,P209.isOpen_onSphere U,hOU (c3 (hsub hy)).2,Subset.rfl,rfl⟩⟩
  obtain ⟨-,-,V,hV,g1,g2,g3⟩ := (hl _ _ _).1 hc
  have m1 := P209.half_mem c
  have m2 := c3 (hsub m1)
  have m3 : c.run (1/2) ∈ W'.loop.trace := (ef.subset m2).1
  obtain rfl : V = W' := by
    refine P357.occ_eq h'.valid hV b1 (not_not.1 fun k => ?_)
    exact disjoint_left.1 (h'.valid.2.2.2 V W' hV b1 k) (g1 (hsub m1)) m3
  obtain ⟨N,n1,n2,-,n3⟩ := g3 _ m1
  -- a point of the left side near the arc
  have T' := P209.sides hv' .left
  obtain ⟨x,⟨x1,x2⟩,x3⟩ := mem_closure_iff.1 (T'.clA m3) (N ∩ O) (n1.inter hO) ⟨n2,m2.2⟩
  have x4 : x ∈ W.left := (n3.symm.subset ⟨x3,x1⟩).1
  have T := P209.sides hv .left
  have ht : t = t' := by
    have q : x ∈ P598.core .marks s.1 a ↔ x ∈ P598.core .marks s'.1 a' :=
      ⟨fun k => (e.subset ⟨k,x2⟩).1,fun k => (e.superset ⟨k,x2⟩).1⟩
    rw [a2, b2] at q
    cases t <;> cases t'
    · rfl
    · exact (disjoint_left.1 (T'.disj.closure_right T'.openA) x3 (q.1 (subset_closure x4))).elim
    · exact (disjoint_left.1 (T.disj.closure_right T.openA) x4 (q.2 (subset_closure x3))).elim
    · rfl
  subst ht
  have : P598.blueAt s.1 a = true ↔ P598.blueAt s'.1 a' = true := by
    rw [a3, b3, Wall.datum, Wall.datum, g2]
  exact Bool.eq_iff_iff.2 this

end CriticalFK.P2176

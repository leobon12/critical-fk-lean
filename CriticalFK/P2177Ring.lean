import CriticalFK.P2148
import CriticalFK.P2137Near

/-! P2177, part 2 (deterministic): the perimeter of a positive address is the length of its rim, so arcs of partner rings which are equal in W have the same length: perimeter times fraction (`ring_length`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2177
open K13 S11 P1832 P1855 P2082 P2148
open P1860 (NiceFan arc_turn turn_zero turn_self)
open P2067 (ringPath turned)
open S04 (boundaryCircle CircleLength boundaryLabel lengthTurn)

variable {W : Window} {r r' : P1832.Tour} {V V' : S12.Address → Visit} {b b' : S12.Address}

/-- **The perimeter of a positive address is the length of its rim.** -/
theorem rim_size (h : Good r V) (hp : (V b).positive = true) : ∃ s, 0 < s ∧ CircleLength (rim r.2.1 (V b).caller) s ∧ P594.perimOf (r.1.1 b) = s := by
  have F : NiceFan r.2.1 (V b).caller := h.tour.nice _ (visit_met h.tour.tour b)
  obtain ⟨-, h0, -⟩ := P2082.fresh h hp
  obtain ⟨s, hs, H⟩ := F.disk
  refine ⟨s, hs, H, ?_⟩
  obtain ⟨⟨p, h1, h2⟩, -⟩ := h.tour.nodes b
  have e : r.1.1 b = .inr p := P2036.nodeAt_inr h1
  have h3 : P594.perimOf (r.1.1 b) = (V b).len r.2.1 .left 0 + (V b).len r.2.1 .right 0 := by
    rw [e, ← h0]
    exact congrArg₂ (· + ·) ((h2.sides 0).1.trans (by rw [add_zero])) ((h2.sides 0).2.trans (by rw [add_zero]))
  rw [h3]
  set ν := rim r.2.1 (V b).caller with hν
  set o := source r.2.1 (V b).caller with ho
  set y₀ := target r.2.1 (V b).caller (V b).goal with hy₀
  have co : ‖o‖ = 1 := F.ends.1
  have c0 : ‖y₀‖ = 1 := (F.ends.2.2 (V b).goal).1
  have l0 : (V b).len r.2.1 .left 0 = s * lengthTurn ν o y₀ := (F.left (V b).goal).trans (arc_turn hs H _ _)
  have r0 : (V b).len r.2.1 .right 0 = s * lengthTurn ν y₀ o := (F.right (V b).goal).trans (arc_turn hs H _ _)
  have a1 := P468.coord_mem hs H (a := o) co y₀
  have a0 : lengthTurn ν o y₀ ≠ 0 := fun h => (F.ends.2.2 (V b).goal).2 (turn_zero hs H co c0 h).symm
  have e1 : lengthTurn ν y₀ o = 1 - lengthTurn ν o y₀ := by
    rw [P468.coord_change hs H (a := o) co c0 co, turn_self hs H co, zero_sub, Int.fract_neg (by rwa [Int.fract_eq_self.2 a1]), Int.fract_eq_self.2 a1]
  rw [l0, r0, e1]; ring

/-- **Equal arcs of partner rings have one length.** -/
theorem ring_length (L : Link W r r' V V') (h : Ring W r r' V V' b b') {S T S' T' : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ T) (h2 : T ≤ 1) (h0' : 0 ≤ S') (h1' : S' ≤ T') (h2' : T' ≤ 1)
    (q : ringPath r.1 r.2 V b '' Icc S T = ringPath r'.1 r'.2 V' b' '' Icc S' T') (hin : ringPath r.1 r.2 V b '' Icc S T ⊆ onSphere W) :
    P594.perimOf (r.1.1 b) * (T - S) = P594.perimOf (r'.1.1 b') * (T' - S') := by
  have g := L.one.good
  have g' := L.two.good
  have m := visit_met g.tour.tour b
  have m' := visit_met g'.tour.tour b'
  obtain ⟨s, hs, H, p⟩ := rim_size g h.pos
  obtain ⟨s', hs', H', p'⟩ := rim_size g' h.pos'
  rw [p, p']
  have hx := (P2082.fresh g h.pos).2.2
  have hx' := (P2082.fresh g' h.pos').2.2
  have f := P231.fits_slot (g.rim.tour.charts.charts _ m)
  have f' := P231.fits_slot (g'.rim.tour.charts.charts _ m')
  have hO : points (caller r.2.1 (V b).caller).node.domain ∩ points W = points (caller r'.2.1 (V' b').caller).node.domain ∩ points W := by
    rw [cell_points g h.pos, cell_points g' h.pos']
    ext w
    have := Set.ext_iff.1 (h.cells L) (pt w)
    have hw : pt w ∈ onSphere W ↔ w ∈ points W := OnePoint.coe_injective.mem_set_image
    rw [mem_inter_iff, mem_inter_iff, hw] at this
    exact this
  set l := P2067.turned r.1 b with hl
  have e : ringPath r.1 r.2 V b = fun c => turnPath (quantum r.2.1 (V b).caller) (V b).touch (P1480.turnTo l c) := rfl
  have e' : ringPath r'.1 r'.2 V' b' = fun c => turnPath (quantum r'.2.1 (V' b').caller) (V' b').touch (P1480.turnTo l c) := by rw [hl, h.turned L]; rfl
  rw [e, turn_image] at q hin
  rw [e', turn_image] at q
  have key := arc_same f f' hO hs H hx hs' H' hx' (g.rim.tour.charts.charts _ m).2.2 (g'.rim.tour.charts.charts _ m').2.2 L.field (g.rim.disks _ m) (g'.rim.disks _ m') (S := if l then 1 - T else S) (T := if l then 1 - S else T)
    (S' := if l then 1 - T' else S') (T' := if l then 1 - S' else T') (by split_ifs <;> linarith) (by split_ifs <;> linarith) (by split_ifs <;> linarith) (by split_ifs <;> linarith) (by split_ifs <;> linarith)
    (by split_ifs <;> linarith) q hin
  split_ifs at key <;> linarith

end CriticalFK.P2177
#print axioms CriticalFK.P2177.ring_length

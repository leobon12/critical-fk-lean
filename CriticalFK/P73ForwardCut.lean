import CriticalFK.P73ForwardLinks

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03 P84

variable {n : ℕ+} {p : ℕ} {T : Decorated n} (h : IsDisk p T)
  {c : Dart n → Bool} (hc : IsColoring T c) (a : BlueCrossed T c)

def forwardBase (i : Fin (forwardPeriod h hc a)) : ForwardOutside a :=
  ⟨blueBase h (forwardAt h hc a i), Finset.mem_compl.mpr (fun hm =>
    triangleBase_uncrossed h _ _
      (inTriangleLoop_crossed T _ ((mem_loopEdgeSet T _ _).mp hm)))⟩

def forwardCut : RingCut (ForwardOutside a) (Fin (forwardPeriod h hc a)) (Dart n) where
  a := submapFlip (loopEdgeSet T (forwardLoop a))ᶜ
  s := cycP _
  w i := c (forwardBase h hc a i).val
  base := forwardBase h hc a
  inj := by
    intro i j hij
    have hf := congrArg (fun z : ForwardOutside a => faceOf T.1 z.val) hij
    change faceOf T.1 (blueBase h (forwardAt h hc a i)) =
      faceOf T.1 (blueBase h (forwardAt h hc a j)) at hf
    rw [triangleBase_face, triangleBase_face] at hf
    have he : forwardAt h hc a i = forwardAt h hc a j :=
      (triangle_blue_unique h hc _ (crossed_not_boundary h (forwardAt h hc a i).val.property)).unique
        rfl hf.symm
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt he)
  trans := cycP_trans
  al := edgeFlip n
  ph := faceRotation T.1.val
  F := forwardSplit h hc a
  flip_out _ := rfl
  flip_ring i := by
    change edgeFlip n (blueLink h (forwardAt h hc a i) true) =
      blueLink h (forwardAt h hc a (cycP _ i)) false
    rw [forwardAt_next]
    exact forwardBlue_flip h hc _
  al_invol := edgeFlip_involutive'
  next_same i := (blueBase_order h hc (forwardAt h hc a i)).2.1
  next_diff i := (blueBase_order h hc (forwardAt h hc a i)).2.2
  next_base i := (blueBase_order h hc (forwardAt h hc a i)).1

theorem forwardCut_cross (x : (forwardCut h hc a).ring.Y) :
    Sum.elim (fun z : ForwardOutside a => z.val.1 ∈ T.2) (fun _ => True) x ↔
      ((forwardCut h hc a).F x).1 ∈ T.2 := by
  rcases x with z | ⟨i, b⟩
  · rfl
  · exact iff_of_true trivial (blueLink_crossed h _ b)

theorem forwardCut_iso : Iso (forwardCut h hc a).ring.gFlip (forwardCut h hc a).ring.gNext
    (Sum.elim (fun z : ForwardOutside a => z.val.1 ∈ T.2) (fun _ => True))
    (edgeFlip n) (faceRotation T.1.val) (dcr T) (forwardCut h hc a).F :=
  ⟨(forwardCut h hc a).F_flip, (forwardCut h hc a).F_next, forwardCut_cross h hc a⟩

def forwardFaces : Fin (forwardPeriod h hc a) ≃
    {f : Face T.1.val // f ∈ loopFaceSet T (forwardLoop a)} :=
  (forwardOrbit h hc a).trans (loopBlueFaceEquiv h hc (forwardLoop a))

theorem forwardPeriod_count : forwardPeriod h hc a =
    loopBaseCount h c (forwardLoop a) true + loopBaseCount h c (forwardLoop a) false := by
  rw [loopBaseCount_add]
  exact (Fintype.card_fin _).symm.trans
    ((Fintype.card_congr (forwardFaces h hc a)).trans (Fintype.card_coe _))

theorem forward_true_count :
    (Finset.univ.filter (fun i => (forwardCut h hc a).w i = true)).card =
      loopBaseCount h c (forwardLoop a) true := by
  apply Finset.card_equiv (forwardFaces h hc a)
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

#print axioms forwardCut_iso
#print axioms forwardPeriod_count
end CriticalFK.P73

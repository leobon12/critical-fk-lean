import CriticalFK.P73RingWord
import CriticalFK.P84Shape

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03 P84

variable {n : ℕ+} {p : ℕ} {T : Decorated n} (h : IsDisk p T)
  {c : Dart n → Bool} (hc : IsColoring T c)

abbrev blueBase (a : BlueCrossed T c) : Dart n :=
  triangleBase h (faceOf T.1 a.val.val) (crossed_not_boundary h a.val.property)

def blueLink (a : BlueCrossed T c) (b : Bool) : Dart n :=
  if b then a.val.val else (triangleMate h a.val).val

include hc in
theorem blueLink_color (a : BlueCrossed T c) (b : Bool) : c (blueLink h a b) = b := by
  cases b
  · exact (triangleMate_color_eq h hc a.val).trans (congrArg Bool.not a.property)
  · exact a.property

theorem blueLink_crossed (a : BlueCrossed T c) (b : Bool) : (blueLink h a b).1 ∈ T.2 := by
  cases b
  · exact (triangleMate h a.val).property
  · exact a.val.property

theorem blueLink_face (a : BlueCrossed T c) (b : Bool) :
    faceOf T.1 (blueLink h a b) = faceOf T.1 a.val.val := by
  cases b
  · exact triangleMate_face h a.val
  · rfl

include hc in
theorem triangle_crossed_color_unique (a : BlueCrossed T c) (x : Dart n)
    (hx : x.1 ∈ T.2) (hf : faceOf T.1 x = faceOf T.1 a.val.val) :
    x = blueLink h a (c x) := by
  rcases (triangle_face_eq_iff h a.val ⟨x, hx⟩).mp hf.symm with he | he
  · have he' := congrArg Subtype.val he
    change x = a.val.val at he'
    rw [he', a.property]; rfl
  · have he' := congrArg Subtype.val he
    change x = (triangleMate h a.val).val at he'
    rw [he', triangleMate_color_eq h hc, a.property]; rfl

include hc in
theorem blueBase_order (a : BlueCrossed T c) :
    faceRotation T.1.val (blueBase h a) = blueLink h a (c (blueBase h a)) ∧
    faceRotation T.1.val (blueLink h a (c (blueBase h a))) =
      blueLink h a (!(c (blueBase h a))) ∧
    faceRotation T.1.val (blueLink h a (!(c (blueBase h a)))) = blueBase h a := by
  let b := blueBase h a
  let f := faceRotation T.1.val
  have hbf : faceOf T.1 b = faceOf T.1 a.val.val := triangleBase_face h _ _
  have hbx : b.1 ∉ T.2 := triangleBase_uncrossed h _ _
  have ht : Tri f (dcr T) b := (tri_iff T b).mp (by
    rw [hbf]; exact h.2.2.2.1 _ (crossed_not_boundary h a.val.property))
  have hx1 : (f b).1 ∈ T.2 := by rcases ht.2.2 with hh | hh | hh <;> tauto
  have hx2 : (f (f b)).1 ∈ T.2 := by rcases ht.2.2 with hh | hh | hh <;> tauto
  have hc1 : c (f b) = c b := by
    rw [coloring_face_step hc]
    exact (not_not.mp (fun hn => hbx ((hc.2 b).mpr hn))).symm
  have hc2 : c (f (f b)) = !(c b) := by
    rw [coloring_face_step hc]
    exact (crossedFlip_color hc ⟨f b, hx1⟩).trans (congrArg Bool.not hc1)
  have he1 : f b = blueLink h a (c b) := by
    have hh := triangle_crossed_color_unique h hc a (f b) hx1
      ((ring_face_step T b).trans hbf)
    rwa [hc1] at hh
  have he2 : f (f b) = blueLink h a (!(c b)) := by
    have hh := triangle_crossed_color_unique h hc a (f (f b)) hx2
      ((ring_face_step T (f b)).trans ((ring_face_step T b).trans hbf))
    rwa [hc2] at hh
  exact ⟨he1, by rw [← he1]; exact he2, by rw [← he2]; exact ht.1⟩

/-- Traversal consistent with the positive order of the ring links. -/
def forwardBlue : Perm (BlueCrossed T c) := (loopBluePerm h hc)⁻¹

theorem forwardBlue_apply (a : BlueCrossed T c) :
    (forwardBlue h hc a).val = triangleMate h (crossedFlip T a.val) := by
  apply (loopAdvance h).injective
  change (loopBluePerm h hc (forwardBlue h hc a)).val = _
  rw [show loopBluePerm h hc (forwardBlue h hc a) = a from apply_symm_apply _ _]
  rw [loopAdvance_mate, crossedFlip_involutive]

theorem forwardBlue_flip (a : BlueCrossed T c) :
    edgeFlip n (blueLink h a true) = blueLink h (forwardBlue h hc a) false := by
  change (crossedFlip T a.val).val = (triangleMate h (forwardBlue h hc a).val).val
  rw [forwardBlue_apply, triangleMate_involutive]

#print axioms blueBase_order
#print axioms forwardBlue_flip
end CriticalFK.P73

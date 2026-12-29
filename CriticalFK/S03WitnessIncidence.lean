import CriticalFK.S03DefsGluing
import CriticalFK.ST1WitnessGeometry

/-! Small occurrence witnesses, including both diagonal choices at a bridge.
These checks exercise the color-dependent cyclic order and actual loop carrier. -/
noncomputable section
namespace CriticalFK.S03
open ST1

def twoTriangleRotation : Rotation 3 :=
  Equiv.swap (0,false) (2,true) * Equiv.swap (0,true) (1,false) *
    Equiv.swap (1,true) (2,false)

def twoTriangleMap : PlanarMap 3 := ⟨twoTriangleRotation, by decide⟩
def twoTriangleSphere : Decorated 3 := (twoTriangleMap, {0,1})
def twoTriangleColor (a : Dart 3) : Bool := !(decide (a = (0,true) ∨ a = (1,false)))

theorem twoTriangle_coloring : IsColoring twoTriangleSphere twoTriangleColor := by unfold IsColoring; decide

theorem twoTriangle_fullyPacked : IsColoredSphere twoTriangleSphere := by
  constructor
  · intro f
    refine f.ind ?_
    intro a
    change faceDegree _ (faceOf _ a) = 3 ∧ crossedDegree _ (faceOf _ a) = 2
    simp only [faceDegree, crossedDegree, faceDarts, faceOf]
    simp_rw [SimpleGraph.ConnectedComponent.eq]
    revert a
    decide
  · exact ⟨twoTriangleColor, twoTriangle_coloring, by decide, by decide⟩

theorem zero_triangle_bridge : IsDisk 2 bridgeEmpty := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · simp only [faceDegree, faceDarts, faceOf]
    simp_rw [SimpleGraph.ConnectedComponent.eq]
    decide
  · simp [crossedDegree, bridgeEmpty]
  · intro f hf
    apply False.elim
    apply hf
    refine f.ind ?_
    intro a
    change faceOf _ a = faceOf _ (root 1)
    simp only [faceOf, SimpleGraph.ConnectedComponent.eq]
    revert a
    decide
  · refine ⟨fun _ => true, ?_, fun _ _ => rfl⟩
    unfold IsColoring
    decide

theorem two_triangle_volume : Fintype.card (Face twoTriangleMap.val) = 2 := by decide

theorem occupied_seam : seam bridgeFull ((0,false),false) = ((0,true),true) := by decide

theorem vacant_seam : seam bridgeEmpty ((0,false),false) = ((0,false),true) := by decide

theorem occupied_next : tutteNext bridgeFull (.inl ((0,false),false)) =
    .inl ((0,true),true) := by
  rw [tutteNext]
  split
  · exact congrArg Sum.inl occupied_seam
  · rename_i h; exact (h (by decide)).elim

theorem vacant_next : tutteNext bridgeEmpty (.inl ((0,false),true)) =
    .inl ((0,false),false) := by
  rw [tutteNext]
  split
  · congr 1
  · rename_i h; exact (h (by decide)).elim

#print axioms twoTriangleMap
#print axioms twoTriangle_fullyPacked
#print axioms zero_triangle_bridge
#print axioms occupied_next
#print axioms vacant_next
end CriticalFK.S03

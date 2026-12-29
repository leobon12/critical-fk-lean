import CriticalFK.P11SphereInversion
import CriticalFK.S43Statements
import CriticalFK.P626Symmetry
import IGBlueprint.Lib.SphereTopology

/-! P626: inversion of an independent critical field and whole-plane CLE.
The reference field is the sphere field with fixed radial maximum. Its law
is invariant under inversion even at the critical parameter. This does not
use a cut law or an identity between the two cut surfaces. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P626
open MoT.Anc IGBlueprint.Lib.SphereTopology

/-- The critical reference field on the punctured plane. -/
def referenceField : Measure (Fld deletedPlane) :=
  (maxZeroC 2 0).map (restrictField deletedPlane)

theorem measurable_reference_restriction :
    Measurable (restrictField deletedPlane : PlaneField → Fld deletedPlane) :=
  Lib.N2_3R.measurable_restrictField le_top

instance : IsProbabilityMeasure referenceField :=
  (Measure.isProbabilityMeasure_map_iff measurable_reference_restriction.aemeasurable).2
    inferInstance

/-- The charge term is included in the transformation of the field. -/
def inverseField : Fld deletedPlane → Fld deletedPlane :=
  chg 2 deletedPlane (fun z => 1 / z)

theorem inverseField_preserving : MeasurePreserving inverseField referenceField referenceField := by
  have hm := measurable_chg 2 MoT.S04C1.conf_inv_plane
  refine ⟨hm, ?_⟩
  unfold referenceField inverseField
  rw [Measure.map_map hm measurable_reference_restriction]
  exact (P11.maxZero_inverse_law 2 0).2

/-- The CLE transformation is the actual homeomorphism of the sphere,
including its values at zero and infinity. -/
def inverseLoops : ST3.LoopCollection → ST3.LoopCollection :=
  ST3.mapCollection invertHomeo

theorem inverseLoops_preserving (hM : S43.WholePlaneMobius)
    {ν : ProbabilityMeasure ST3.LoopCollection} (hν : S43.IsWholePlaneNestedCLE4 ν) :
    MeasurePreserving inverseLoops (ν : Measure ST3.LoopCollection) ν := by
  have hm : Measurable inverseLoops := (ST3.mapCollection_continuous invertHomeo).measurable
  have he := hM ν hν 0 1 1 0 (by norm_num) invertHomeo (by
    intro w hw
    have hw' : w ≠ 0 := by simpa using hw
    simpa [invertHomeo, one_div, pt] using invert_pt_of_ne hw')
  exact ⟨hm, congrArg (fun m : ProbabilityMeasure ST3.LoopCollection =>
    (m : Measure ST3.LoopCollection)) he⟩

def inversePair : Fld deletedPlane × ST3.LoopCollection →
    Fld deletedPlane × ST3.LoopCollection := Prod.map inverseField inverseLoops

theorem inversePair_preserving (hM : S43.WholePlaneMobius)
    {ν : ProbabilityMeasure ST3.LoopCollection} (hν : S43.IsWholePlaneNestedCLE4 ν) :
    MeasurePreserving inversePair (referenceField.prod (ν : Measure ST3.LoopCollection))
      (referenceField.prod (ν : Measure ST3.LoopCollection)) :=
  inverseField_preserving.prod (inverseLoops_preserving hM hν)

end CriticalFK.P626

#print axioms CriticalFK.P626.inverseField_preserving
#print axioms CriticalFK.P626.inverseLoops_preserving
#print axioms CriticalFK.P626.inversePair_preserving

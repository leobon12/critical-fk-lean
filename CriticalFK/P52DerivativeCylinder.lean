import CriticalFK.P52ChartArea
import CriticalFK.P52NullSets
import CriticalFK.P47Limit

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01

theorem U2_5_DerivativeCylinder_of (h1 : CriticalFK.S01.L2_2)
    (h2 : CriticalFK.S01.U2_1_Ceiling) :
    CriticalFK.S01.U2_5_DerivativeCylinder := by
  have hA : L2_5 := P47.L2_5_of (diskStatement h1)
  refine ⟨cylinder_area_identification hA, fun V hi => ?_⟩
  have hm := measurable_cylinderChart hi
  have ha := cylinderChart_area h1 hA hi
  have hD := cylinderChart_locGFF hi
  refine ⟨hm.aemeasurable, ?_, ?_, ?_⟩
  · exact ((P47.measurable_criticalChaos V).comp hm).aemeasurable.congr ha
  · intro φ hφ
    have ht := randomField_derivative h1 h2 hm hD φ hφ
    refine ⟨fun ε _ => ((P53.measurable_derivativePair V ε φ).comp hm).aemeasurable,
      ?_, ht.2⟩
    apply TendstoInMeasure.congr_right _ ht.1
    exact ha.mono fun ω he => by dsimp only; rw [he]
  · intro K hK hKU
    exact randomField_variation h1 h2 hm hD hK hKU

#print axioms U2_5_DerivativeCylinder_of
#print axioms U2_5_NullSets_of
end CriticalFK.P52

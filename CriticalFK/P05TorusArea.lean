import CriticalFK.P05Torus
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace CriticalFK.P05

/-- Lebesgue area on the unit flat torus, of total mass one. -/
def torusArea : Measure Torus := addHaarMeasure ⊤

instance : IsAddHaarMeasure torusArea :=
  inferInstanceAs (IsAddHaarMeasure (addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts Torus)))

instance : IsProbabilityMeasure torusArea :=
  IsProbabilityMeasure.mk addHaarMeasure_self

end CriticalFK.P05

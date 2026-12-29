import CriticalFK.S13StatementsSpatial
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! P313: measurability of the countable regularized profiles, pp. 127–128. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace CriticalFK.P313

/-- Countable regularization preserves measurability, including infinite readings. -/
theorem U7_4_envelope_Borel_of : S13.U7_4_envelope_Borel := by
  intro Ω _ W a h
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro q
    exact Measurable.iSup fun k => Measurable.liminf fun n => h n q k
  · apply Measurable.of_eval
    intro q
    exact Measurable.iSup fun k => Measurable.limsup fun n => h n q k

#print axioms U7_4_envelope_Borel_of

end CriticalFK.P313

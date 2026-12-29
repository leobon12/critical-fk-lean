import CriticalFK.P1831Assemble
import CriticalFK.P1831Plan
import CriticalFK.P1832Plan

/-! One set of gaps is enough: the gaps of P1832 give `TreeSettled` and the two targets; Gap1 to Gap7 of P1831Plan are then not needed. -/

namespace CriticalFK.P1831
open MeasureTheory

/-- The tree is settled, from the gaps of P1832 (its Gap8, on the cells, is not needed). -/
theorem treeSettled_of_P1832 (h0 : P1832.Gap0) (h1 : P1832.Gap1) (h2 : P1832.Gap2) (h3 : P1832.Gap3) (h4 : P1832.Gap4) (h5 : P1832.Gap5)
    (h6 : P1832.Gap6) (h7 : P1832.Gap7) : TreeSettled := fun κ Ω _ x _ hx =>
  P1832.settled_plan h0 h1 h2 h3 h4 h5 h6 h7 κ Ω x hx.surface hx.near measurable_fst (Filter.Eventually.of_forall fun _ => rfl)

/-- The repaired Gap6 and Gap7 follow from the gaps of P1832. -/
theorem Gap6_repaired (h0 : P1832.Gap0) (h1 : P1832.Gap1) (h2 : P1832.Gap2) (h3 : P1832.Gap3) (h4 : P1832.Gap4) (h5 : P1832.Gap5)
    (h6 : P1832.Gap6) (h7 : P1832.Gap7) (h8 : P1832.Gap8) : Gap6' ∧ Gap7' :=
  ⟨P1832.Gap6_plan h0 h1 h2 h3 h4 h5 h6 h7 h8,P1832.Gap7_plan h0 h1 h2 h3 h4 h5 h6 h7 h8⟩

end CriticalFK.P1831
#print axioms CriticalFK.P1831.Gap6_repaired
#print axioms CriticalFK.P1831.treeSettled_of_P1832

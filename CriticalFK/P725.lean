import CriticalFK.P626Plan
import CriticalFK.P606Names
import CriticalFK.P38DiskLaw

/-! Gap7 of P626: the chosen law `S49.wholeP` is a whole-plane nested CLE4 law.
The only input is the earlier named step `S43.WholePlane` (owner P38). The two
equivalences show that nothing weaker than existence of the limit suffices. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P725

/-- Truth test: the statement about the choice is exactly existence of a law. -/
theorem Gap7_iff_exists :
    P626.Gap7 ↔ ∃ ν : ProbabilityMeasure ST3.LoopCollection, S43.IsWholePlaneNestedCLE4 ν :=
  ⟨fun h => ⟨_, h⟩, fun h => Classical.epsilon_spec h⟩

/-- Given the layer theorem, `Gap7` is exactly weak convergence of P38's canonical
disk laws of radii `n + 1`. This is weaker than the full step `S43.WholePlane`. -/
theorem Gap7_iff_exhaustion (h : S43.U6_1a) :
    P626.Gap7 ↔ ∃ ν : ProbabilityMeasure ST3.LoopCollection,
      Tendsto (P38.s43ExhaustionLaw h) atTop (𝓝 ν) := by
  rw [Gap7_iff_exists]
  exact exists_congr (P38.s43_wholePlane_iff_exhaustion h)

/-- The requested bridge, from the earlier named step only. -/
theorem Gap7_of (h : S43.WholePlane) : P626.Gap7 :=
  P606.wholeP_spec_of h

#print axioms Gap7_iff_exists
#print axioms Gap7_iff_exhaustion
#print axioms Gap7_of

end CriticalFK.P725

import CriticalFK.S21DefsTests

/-! Origin placement correction, pp.197–198. A long transmitted arc has long
end margins. An origin near its center need not have long directed distances
from its own starting point. `LongPlacement` remains the obstruction predicate. -/
namespace CriticalFK.S21

def LongArcPlacement (p : ChargePlacement) (clearance : ℝ) : Prop :=
  p.available = true ∧ p.pending = true ∧ p.cyclicOrderPreserved = true ∧
  clearance < p.leftMargin ∧ clearance < p.rightMargin

def centeredLongArc : ChargePlacement := ⟨true, true, true, 100, 100, 0, 200, 0⟩

example : LongArcPlacement centeredLongArc 10 := by
  norm_num [LongArcPlacement, centeredLongArc]
example : ¬ LongPlacement centeredLongArc 10 := by
  norm_num [LongPlacement, centeredLongArc]

end CriticalFK.S21

import CriticalFK.S41Lines

/-! P435, part 1: (C2) from Q9. The versions sampled from ∞ have the same laws (`S41Lines`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory IGBlueprint MoT

namespace CriticalFK.P435
open S41

theorem C2_of (h : CriticalFK.S41.Q9_first) (r : CriticalFK.S41.Q9_reflect) (m : CriticalFK.S41.Q9_match) : CriticalFK.S41.C2 := fun back t =>
  ⟨secondCut_back back t (by cases t; exacts [r h, h]), by rw [lineLaw_eq]; exact m t⟩

end CriticalFK.P435

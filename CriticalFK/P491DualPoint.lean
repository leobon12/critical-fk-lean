import CriticalFK.S48DefsLevel

/-! A corner exchange which also exchanges the two interface segments. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491

abbrev dualPoint := S48.swapCorners
lemma dualPoint_involutive : Function.Involutive dualPoint := S48.swapCorners_involutive
lemma dualPoint_continuous : Continuous dualPoint := S48.swapCorners_continuous
abbrev dualHomeomorph := S48.swapCornersHomeomorph
lemma dualPoint_corner_zero : dualPoint (ST1.triangleCorner 0) = ST1.triangleCorner 2 :=
  S48.swapCorners_corner_zero
lemma dualPoint_corner_one : dualPoint (ST1.triangleCorner 1) = ST1.triangleCorner 1 :=
  S48.swapCorners_corner_one
lemma dualPoint_corner_two : dualPoint (ST1.triangleCorner 2) = ST1.triangleCorner 0 :=
  S48.swapCorners_corner_two
lemma dualPoint_segment {m n : ℕ+} {A : Finset (ST1.Edge m)} {B : Finset (ST1.Edge n)}
    (t : ST1.Flag m) (u : ST1.Flag n) (h : (t.1.1 ∈ A) ↔ (u.1.1 ∉ B))
    (s : unitInterval) :
    dualPoint (ST1.segmentPoint A t s) = ST1.segmentPoint B u s :=
  S48.swapCorners_segment t u h s

end CriticalFK.P491

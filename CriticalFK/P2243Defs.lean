import CriticalFK.P2052Repair
import CriticalFK.P1856Plan
import CriticalFK.P2052Plan

/-! P2243: the head of the central ring. `P1856.Case.Exact` is false when two scenes differ in the number of inner bases before the first outer
base of the central ring. With `P2052.ExactR` (same head) the assembly `P1856.moving_of` needs the piece `Heads`: moving one triangle within a run does not change the costs beyond the buffers. -/
namespace CriticalFK.P2243
open P1856

/-- The assembly `P1856.moving_of` with scenes compared only for equal heads, and only with scenes which leave no step out. -/
def Heads : Prop := Base → (Locates fun _ _ _ _ => True) → (∀ C : Case, C.Settles) → (∀ C : Case, P2052.ExactR C) →
  (∀ C : Case, ∀ Z, IsCompact Z → C.Forces Z fun S _ => P2247.Closed S Z) →
  (∀ e, Transfers e) → MovingReadout

/-- `P1856.MovingReadout` from the pieces, with the repaired text of the eighth piece. -/
theorem moving_plan (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem) (h3 : CriticalFK.S02.T1_1)
    (h4 : CriticalFK.S02.CLE4SphereLaw) (h5 : CriticalFK.S08.P5_9)
    (g1 : CriticalFK.P1856.Gap1) (g2 : CriticalFK.P1856.Gap2) (g3 : CriticalFK.P1856.Gap3) (g4 : CriticalFK.P1856.Gap4)
    (g5 : CriticalFK.P1856.Gap5) (g6 : CriticalFK.P1856.Gap6) (g7 : CriticalFK.P1856.Gap7) (g8 : CriticalFK.P2052.Gap8R)
    (g9 : CriticalFK.P1856.Gap9) (g10 : CriticalFK.P1856.Gap10) (g11 : CriticalFK.P2243.Heads) (g12 : CriticalFK.P2052.Gap5) : CriticalFK.P1856.MovingReadout := by
  have hB : Base := ⟨h1, h2, h3, h4, h5⟩
  exact g11 hB (locates_all (g2 hB) (g3 hB) (g4 hB)) (g1 hB) (g8 hB g5 (g7 hB g5 g6)) (g12 hB) fun e => by
    cases e
    · exact g9
    · exact g10

end CriticalFK.P2243

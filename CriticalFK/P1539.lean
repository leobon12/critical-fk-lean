import CriticalFK.P1629Plan
import CriticalFK.P867Plan
import CriticalFK.P1334

/-! `P867.Gap2` (no integer relation between the free integers) follows from the proved pieces of the plan P1682, through `P1629.relation_free`. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1539
open I01 P867 P1629

theorem macro_closed (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : MacroPieces :=
  ⟨CriticalFK.P1733.Gap1_of, CriticalFK.P1734.twoSides_closed, CriticalFK.P1735.Gap3_of, CriticalFK.P1736.Gap4_of hT hF,
    CriticalFK.P1737.Gap5_of hT hF, CriticalFK.P1738.Gap6_of hT hF⟩

theorem Gap2_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P867.Gap2 := by
  intro Ω _ p hp hm c _ bound
  filter_upwards [relation_free hT hF (macro_closed hT hF) (extr_of hp hm) c bound] with z hz hs _ α γ κ hα hall
  obtain ⟨j, h1, h2⟩ := ((hz hs (P1334.form α) (P1334.form γ) κ (P1334.form_ne hα)).and hall).exists
  exact h1 (by simpa only [P1334.form_apply] using h2)

end CriticalFK.P1539
#print axioms CriticalFK.P1539.Gap2_of

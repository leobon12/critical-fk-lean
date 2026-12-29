import CriticalFK.P1514
import CriticalFK.P1644
import CriticalFK.P1645Final
import CriticalFK.P1646
import CriticalFK.P1647Last
import CriticalFK.P1648
import CriticalFK.P1649
import CriticalFK.P965Plan
import CriticalFK.P965Shared

/-! The plan P965 with all its pieces put in. -/

theorem CriticalFK.P965.Gap4_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem) :
    CriticalFK.P551.Gap4 :=
  (@CriticalFK.P965.Gap4_plan h1 h2 (@CriticalFK.P965.Gap2_of_shared (@CriticalFK.P1514.Gap2_of h1 h2)) (@CriticalFK.P1644.Gap3_of h1 h2) (@CriticalFK.P1645.Gap4_of h1 h2) CriticalFK.P1646.Gap5_of (@CriticalFK.P1647.Gap6_of h1 h2) (@CriticalFK.P1648.Gap7_of h1 h2) (@CriticalFK.P1649.Gap8_of h1 h2))

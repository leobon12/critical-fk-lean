import CriticalFK.P1682Plan
import CriticalFK.P1733
import CriticalFK.P1734Close
import CriticalFK.P1735
import CriticalFK.P1736
import CriticalFK.P1737
import CriticalFK.P1738Final

/-! The plan P1682 with all its pieces put in. -/

theorem CriticalFK.P1682.Gap1_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem) :
    CriticalFK.P1630.Gap1 :=
  (@CriticalFK.P1682.Gap1_plan h1 h2 CriticalFK.P1733.Gap1_of CriticalFK.P1734.twoSides_closed CriticalFK.P1735.Gap3_of (@CriticalFK.P1736.Gap4_of h1 h2) (@CriticalFK.P1737.Gap5_of h1 h2) (@CriticalFK.P1738.Gap6_of h1 h2))

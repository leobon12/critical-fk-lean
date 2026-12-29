import CriticalFK.P1158Plan
import CriticalFK.P1612
import CriticalFK.P1613
import CriticalFK.P1614Gap3
import CriticalFK.P1615
import CriticalFK.P1616Gap5
import CriticalFK.P1617
import CriticalFK.P1618
import CriticalFK.P1619

/-! The plan P1158 with all its pieces put in. -/

theorem CriticalFK.P1158.Gap2_of
    (h1 : CriticalFK.I01.BlockReadoutBorel)
    (h2 : CriticalFK.I01.ChartCutBorel) :
    CriticalFK.P594.Gap2 :=
  (@CriticalFK.P1158.Gap2_plan h1 h2 CriticalFK.P1612.Gap1_of CriticalFK.P1613.Gap2_of CriticalFK.P1614.Gap3_of CriticalFK.P1615.Gap4_of CriticalFK.P1616.Gap5_of CriticalFK.P1617.Gap6_of CriticalFK.P1618.Gap7_of CriticalFK.P1619.Gap8_of)

import CriticalFK.P594Plan
import CriticalFK.P1157Final
import CriticalFK.P1158Final
import CriticalFK.P1159
import CriticalFK.P1160
import CriticalFK.P1161

/-! `I01.P7_19_actual` (Proposition 7.19 for the maps with n edges) from the finished pieces of P594. -/

theorem CriticalFK.P594.P7_19_actual_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem)
    (hread : CriticalFK.I01.BlockReadoutBorel) (hcut : CriticalFK.I01.ChartCutBorel)
    (h6 : CriticalFK.S13.U7_4_reservoir) (h7 : CriticalFK.I01.T7_17_actual) : CriticalFK.I01.P7_19_actual :=
  CriticalFK.P594.P7_19_actual_plan (CriticalFK.P1157.Gap1_of hread hcut) (CriticalFK.P1158.Gap2_of hread hcut)
    (CriticalFK.P1159.Gap3_of hT hF hcut hread) (CriticalFK.P1160.Gap4_of hT hF) CriticalFK.P1161.Gap5_of h6 h7
#print axioms CriticalFK.P594.P7_19_actual_of

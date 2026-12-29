import CriticalFK.P1065Plan
import CriticalFK.P1205Final
import CriticalFK.P1206
import CriticalFK.P1207Gap3
import CriticalFK.P1208HandIn
import CriticalFK.P1209Final
import CriticalFK.P1210
import CriticalFK.P1211
import CriticalFK.P1212

/-! The plan P1065 with all its pieces put in. -/

theorem CriticalFK.P1065.Gap3_of :
    CriticalFK.P1018.Gap3 :=
  (@CriticalFK.P1065.Gap3_plan CriticalFK.P1205.Gap1_of CriticalFK.P1206.Gap2_of CriticalFK.P1207.Gap3_of CriticalFK.P1208.Gap4_of CriticalFK.P1209.Gap5_of CriticalFK.P1210.Gap6_of CriticalFK.P1211.Gap7_of CriticalFK.P1212.Gap8_of)

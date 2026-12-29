import CriticalFK.P1166Plan
import CriticalFK.P1240Final
import CriticalFK.P1241
import CriticalFK.P1242
import CriticalFK.P1243Final
import CriticalFK.P1244

/-! The plan P1166 with all its pieces put in. -/

theorem CriticalFK.P1166.Gap2_of
    (h1 : CriticalFK.S43.U6_1a_signs) :
    CriticalFK.P1084.Gap2 :=
  (@CriticalFK.P1166.Gap2_plan h1 CriticalFK.P1240.Gap1_of CriticalFK.P1241.Gap2_of CriticalFK.P1242.Gap3_of CriticalFK.P1243.Gap4_of CriticalFK.P1244.Gap5_of)

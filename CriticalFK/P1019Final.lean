import CriticalFK.P1019Plan
import CriticalFK.P1186
import CriticalFK.P1187
import CriticalFK.P1188

/-! The plan P1019 with all its pieces put in. -/

theorem CriticalFK.P1019.Gap3_of
    (h1 : CriticalFK.S43.U6_1a_signs) :
    CriticalFK.P801.Gap3 :=
  (@CriticalFK.P1019.Gap3_plan h1 CriticalFK.P1186.Gap1_of CriticalFK.P1187.Gap2_of CriticalFK.P1188.Gap3_of)

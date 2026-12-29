import CriticalFK.P1171Plan
import CriticalFK.P1304
import CriticalFK.P1305
import CriticalFK.P1306
import CriticalFK.P1307
import CriticalFK.P1308Final
import CriticalFK.P1309

/-! The plan P1171 with all its pieces put in. -/

theorem CriticalFK.P1171.Gap1_of
    (h1 : CriticalFK.S02.CLE4SphereLaw) :
    CriticalFK.P1014.Gap1 :=
  (@CriticalFK.P1171.Gap1_plan h1 CriticalFK.P1304.Gap1_of CriticalFK.P1305.Gap2_of CriticalFK.P1306.Gap3_of CriticalFK.P1307.Gap4_of CriticalFK.P1308.Gap5_of CriticalFK.P1309.Gap6_of)

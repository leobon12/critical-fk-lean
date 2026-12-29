import CriticalFK.P1345Plan
import CriticalFK.P1334Close
import CriticalFK.P1335Closed
import CriticalFK.P1336
import CriticalFK.P1337
import CriticalFK.P1338Gap

/-! `P553.Gap6`, `P553.Gap7` from the finished pieces. -/
namespace CriticalFK.P1345

theorem Gap6_closed (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P553.Gap6 :=
  Gap6_plan (CriticalFK.P1334.Gap1_of hT hF) CriticalFK.P1335.Gap2_of (CriticalFK.P1336.Gap3_of hT hF)
    (CriticalFK.P1337.Gap4_of hT hF) (CriticalFK.P1338.Gap1_of hT hF)

theorem Gap7_closed (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P553.Gap7 :=
  Gap7_plan (CriticalFK.P1334.Gap1_of hT hF) CriticalFK.P1335.Gap2_of (CriticalFK.P1336.Gap3_of hT hF)
    (CriticalFK.P1337.Gap4_of hT hF) (CriticalFK.P1338.Gap1_of hT hF)

end CriticalFK.P1345


import CriticalFK.P928Plan
import CriticalFK.P975Main
import CriticalFK.P976
import CriticalFK.P977Close

/-! The plan P928 with all its pieces put in. -/

theorem CriticalFK.P928.Gap2_of
    (h1 : CriticalFK.S44.Q13_transport) :
    CriticalFK.P474.Gap2 :=
  (@CriticalFK.P928.Gap2_plan CriticalFK.P975.Gap1_of CriticalFK.P976.Gap2_of (@CriticalFK.P977.Gap3_of h1))

import CriticalFK.P931Plan
import CriticalFK.P978
import CriticalFK.P979Final

/-! The plan P931 with all its pieces put in. -/

theorem CriticalFK.P931.Gap5_of
    (h1 : CriticalFK.S44.Q13_transport)
    (h2 : CriticalFK.S44.Q13_fresh)
    (h3 : CriticalFK.S44.P5_3) :
    CriticalFK.P474.Gap5 :=
  (@CriticalFK.P931.Gap5_plan h1 h2 h3 CriticalFK.P978.Gap1_of CriticalFK.P979.Gap2_of)

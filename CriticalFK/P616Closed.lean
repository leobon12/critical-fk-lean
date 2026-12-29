import CriticalFK.P616Plan
import CriticalFK.P934
import CriticalFK.P935Main
import CriticalFK.P936
import CriticalFK.P937
import CriticalFK.P938
import CriticalFK.P939
import CriticalFK.P940
import CriticalFK.P941Final

/-! The plan P616 with all its pieces put in. -/

theorem CriticalFK.P616.E3_transfer_of
    (h1 : CriticalFK.S49.E1_polar)
    (h2 : CriticalFK.S49.E1_sphere)
    (h3 : CriticalFK.S49.E1_twoEnded)
    (h4 : CriticalFK.S49.E1_loops)
    (h5 : CriticalFK.S49.LoopNames)
    (h6 : CriticalFK.S49.E2_deep)
    (h7 : CriticalFK.S49.E2_count)
    (h8 : CriticalFK.S43.NestedDisk)
    (h9 : CriticalFK.S43.WholePlane)
    (h10 : CriticalFK.S43.WholePlaneMobius) :
    CriticalFK.S49.E3_transfer :=
  (@CriticalFK.P616.E3_transfer_plan CriticalFK.P934.Gap1_of CriticalFK.P935.Gap2_of CriticalFK.P936.Gap3_of CriticalFK.P937.Gap4_of CriticalFK.P938.Gap5_of CriticalFK.P939.Gap6_of CriticalFK.P940.Gap7_of (@CriticalFK.P941.Gap8_of h1) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)

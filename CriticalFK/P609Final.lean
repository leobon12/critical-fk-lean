import CriticalFK.P609Plan
import CriticalFK.P984Layer
import CriticalFK.P985Tree
import CriticalFK.P986Final
import CriticalFK.P987Final
import CriticalFK.P988Final
import CriticalFK.P989Final
import CriticalFK.P990Final

/-! The plan P609 with all its pieces put in. -/

theorem CriticalFK.P609.E2_loops_of
    (h1 : CriticalFK.S43.U6_1a)
    (h2 : CriticalFK.S41.C2) :
    CriticalFK.S49.E2_loops :=
  (@CriticalFK.P609.E2_loops_plan h1 h2 CriticalFK.P984.Gap1_of CriticalFK.P985.Gap2_of CriticalFK.P986.Gap3_of CriticalFK.P987.Gap4_of CriticalFK.P988.Gap5_of CriticalFK.P989.Gap6_of CriticalFK.P990.Gap7_of)

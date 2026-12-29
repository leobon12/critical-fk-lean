import CriticalFK.P474Plan
import CriticalFK.P927Main
import CriticalFK.P928Final
import CriticalFK.P929Final
import CriticalFK.P930Final
import CriticalFK.P931Final
import CriticalFK.P932Final
import CriticalFK.P933Final

/-! The plan P474 with all its pieces put in. -/

theorem CriticalFK.P474.R_launch_of
    (h1 : CriticalFK.S44.Q13_transport) :
    CriticalFK.S44.R_launch :=
  (@CriticalFK.P474.R_launch_plan CriticalFK.P927.Gap1_of (@CriticalFK.P928.Gap2_of h1))

theorem CriticalFK.P474.R_lists_of
    (h1 : CriticalFK.S44.Q13_target)
    (h2 : CriticalFK.S44.Q13_transport)
    (h3 : CriticalFK.S44.P5_3)
    (h4 : CriticalFK.S44.P5_3_mixed)
    (h5 : CriticalFK.S44.Q13_fork) :
    CriticalFK.S44.R_lists :=
  (@CriticalFK.P474.R_lists_plan h1 h2 h3 h4 (@CriticalFK.P929.Gap3_of h1 h2 h3 h4) (@CriticalFK.P930.Gap4_of h5 h2 h3 h4))

theorem CriticalFK.P474.R_fork_of
    (h1 : CriticalFK.S44.Q13_transport)
    (h2 : CriticalFK.S44.Q13_fresh)
    (h3 : CriticalFK.S44.P5_3)
    (h4 : CriticalFK.S10.U6_1a)
    (h5 : CriticalFK.S44.Q13_trunk)
    (h6 : CriticalFK.S44.TourUnique)
    (h7 : CriticalFK.S04.U4_3_intrinsic_version)
    (h8 : CriticalFK.S44.Q13_fork)
    (h9 : CriticalFK.S44.R_lists) :
    CriticalFK.S44.R_fork :=
  (@CriticalFK.P474.R_fork_plan (@CriticalFK.P931.Gap5_of h1 h2 h3) (@CriticalFK.P932.Gap6_of h4 h5 h6 h7 h1 h3) (@CriticalFK.P933.Gap7_of h8 h1 h3 h2 h9))

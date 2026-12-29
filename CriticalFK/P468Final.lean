import CriticalFK.P468Plan
import CriticalFK.P727
import CriticalFK.P728
import CriticalFK.P729
import CriticalFK.P730
import CriticalFK.P731Root
import CriticalFK.P732
import CriticalFK.P733

/-! The plan P468 with all its pieces put in. -/

theorem CriticalFK.P468.Q15_children_of
    (h1 : CriticalFK.S44.CritMap_exists)
    (h2 : CriticalFK.S44.Q13_loops)
    (h3 : CriticalFK.S44.Q14_link)
    (h4 : CriticalFK.S44.Q14_beads)
    (h5 : CriticalFK.S44.Q14_scale)
    (h6 : CriticalFK.S44.Q13_transport) :
    CriticalFK.S44.Q15_children :=
  (@CriticalFK.P468.Q15_children_plan (@CriticalFK.P727.Gap1_of h1 h2) (@CriticalFK.P728.Gap2_of h3 h4 h5) (@CriticalFK.P729.Gap3_of h6 h3) CriticalFK.P730.Gap4_of)

theorem CriticalFK.P468.Q15_roots_of
    (h1 : CriticalFK.S44.CritMap_exists)
    (h2 : CriticalFK.S44.Q13_loops)
    (h3 : CriticalFK.S44.Q14_link)
    (h4 : CriticalFK.S44.Q14_beads)
    (h5 : CriticalFK.S44.Q14_scale)
    (h6 : CriticalFK.S44.Q13_transport) :
    CriticalFK.S44.Q15_roots :=
  (@CriticalFK.P468.Q15_roots_plan (@CriticalFK.P727.Gap1_of h1 h2) (@CriticalFK.P728.Gap2_of h3 h4 h5) (@CriticalFK.P729.Gap3_of h6 h3) CriticalFK.P731.Gap5_of CriticalFK.P732.Gap6_of CriticalFK.P733.Gap7_of)

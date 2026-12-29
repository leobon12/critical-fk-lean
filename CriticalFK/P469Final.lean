import CriticalFK.P469Plan
import CriticalFK.P764
import CriticalFK.P765Clock
import CriticalFK.P766Final
import CriticalFK.P767
import CriticalFK.P768
import CriticalFK.P769
import CriticalFK.P770Select
import CriticalFK.P771

/-! The plan P469 with all its pieces put in. -/

theorem CriticalFK.P469.Q15_lengths_of
    (h1 : CriticalFK.S44.CritMap_exists)
    (h2 : CriticalFK.S44.Q13_loops)
    (h3 : CriticalFK.S44.Q13_fork)
    (h4 : CriticalFK.S44.Q13_fresh)
    (h5 : CriticalFK.S44.Q13_transport)
    (h6 : CriticalFK.S44.Q13_meet)
    (h7 : CriticalFK.S44.Q13_dense)
    (h8 : CriticalFK.S44.Q13_trunk)
    (h9 : CriticalFK.S44.TourUnique)
    (h10 : CriticalFK.S44.Q14_link)
    (h11 : CriticalFK.S44.Q14_beads)
    (h12 : CriticalFK.S44.Q14_family)
    (h13 : CriticalFK.S44.Q14_scale)
    (h14 : CriticalFK.S42.Q12_pair)
    (h15 : CriticalFK.S44.Q14_cells)
    (h16 : CriticalFK.S44.Q15_children)
    (h17 : CriticalFK.S44.Q15_roots)
    (h18 : CriticalFK.S07.L5_5a)
    (h19 : CriticalFK.S44.CriticalReadout_measurable) :
    CriticalFK.S44.Q15_lengths :=
  (@CriticalFK.P469.Q15_lengths_plan (@CriticalFK.P764.Gap1_of h1 h2) CriticalFK.P765.Gap2_of (@CriticalFK.P766.Gap3_of h3 h4 h5 h2 h6 h7 h8 h1 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19) h10 h11 h12 h13 h14 h16 h17)

theorem CriticalFK.P469.Q15_path_of
    (h1 : CriticalFK.S44.CritMap_exists)
    (h2 : CriticalFK.S44.Q14_link)
    (h3 : CriticalFK.S44.Q14_beads)
    (h4 : CriticalFK.S44.Q14_family)
    (h5 : CriticalFK.S44.Q14_scale)
    (h6 : CriticalFK.S42.Q12_pair)
    (h7 : CriticalFK.S44.Q15_children)
    (h8 : CriticalFK.S44.Q15_lengths)
    (h9 : CriticalFK.S07.L5_5a) :
    CriticalFK.S44.Q15_path :=
  (@CriticalFK.P469.Q15_path_plan CriticalFK.P767.Gap4_of (@CriticalFK.P768.Gap5_of h1) h2 h3 h4 h5 h6 h7 h8 h9)

theorem CriticalFK.P469.Q15_marked_of
    (h1 : CriticalFK.S44.Q14_link)
    (h2 : CriticalFK.S44.Q14_beads)
    (h3 : CriticalFK.S44.Q14_family)
    (h4 : CriticalFK.S44.Q14_scale)
    (h5 : CriticalFK.S42.Q12_pair)
    (h6 : CriticalFK.S44.Q14_cells)
    (h7 : CriticalFK.S44.Q15_children)
    (h8 : CriticalFK.S44.Q15_roots)
    (h9 : CriticalFK.S44.Q15_lengths)
    (h10 : CriticalFK.S44.Q15_path) :
    CriticalFK.S44.Q15_marked :=
  (@CriticalFK.P469.Q15_marked_plan CriticalFK.P769.Gap6_of CriticalFK.P770.Gap7_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)

theorem CriticalFK.P469.Q13_dense_of
    (h1 : CriticalFK.S44.Q13_meet)
    (h2 : CriticalFK.S44.Q14_beads)
    (h3 : CriticalFK.S44.Q14_family)
    (h4 : CriticalFK.S42.Q12_pair) :
    CriticalFK.S44.Q13_dense :=
  (@CriticalFK.P469.Q13_dense_plan CriticalFK.P771.Gap8_of h1 h2 h3 h4)

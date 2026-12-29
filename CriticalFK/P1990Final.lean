import CriticalFK.P1990Plan
import CriticalFK.P2083Final
import CriticalFK.P2085
import CriticalFK.P2086
import CriticalFK.P2087

/-! The plan P1990 with all its pieces put in. -/

theorem CriticalFK.P1990.Gap4_of
    (h1 : CriticalFK.S02.CLE4SphereLaw)
    (h2 : CriticalFK.S10.P6_1)
    (h3 : CriticalFK.S43.U6_1a)
    (h4 : CriticalFK.S43.U6_1a_signs)
    (h5 : CriticalFK.S10.U6_1c_disk)
    (h6 : CriticalFK.S10.U6_1c_removal)
    (h7 : CriticalFK.S08.P5_9)
    (h8 : CriticalFK.S44.Q13_chart)
    (h9 : CriticalFK.S44.Q13_fresh)
    (h10 : CriticalFK.S44.Q13_transport)
    (h11 : CriticalFK.S44.CritMap_exists)
    (h12 : CriticalFK.S44.Q13_trunk)
    (h13 : CriticalFK.S44.Q13_loops)
    (h14 : CriticalFK.S44.Q13_dense)
    (h15 : CriticalFK.S10.L6_8) :
    CriticalFK.P1998.Gap4 :=
  (@CriticalFK.P1990.Gap4_plan h1 h2 (@CriticalFK.P2083.Gap1_of h3 h4 h1 h5 h6 h2 h7) (@CriticalFK.P2083.Gap2_of h3 h4 h1 h5 h6 h2 h7 h8 h9 h10 h11 h12 h13 h14) (@CriticalFK.P2085.Gap3_of h4 h1 h2 h8 h9 h10 h11 h12 h13 h14) (@CriticalFK.P2086.Gap4_of h1 h2) (@CriticalFK.P2087.Gap5_of h1 h2 h15))

import CriticalFK.P1550Plan
import CriticalFK.P1894
import CriticalFK.P1897
import CriticalFK.P1898
import CriticalFK.P2033
import CriticalFK.P2034
import CriticalFK.P2035

/-! The plan P1550 with all its pieces put in. -/

theorem CriticalFK.P1550.PatchPools_of
    (h1 : CriticalFK.I01.FieldInputMeasurable)
    (h2 : CriticalFK.S43.U6_1a_signs)
    (h3 : CriticalFK.S02.CLE4SphereLaw)
    (h4 : CriticalFK.S10.U6_1c_disk)
    (h5 : CriticalFK.S10.U6_1c_removal)
    (h6 : CriticalFK.S10.P6_1)
    (h7 : CriticalFK.S10.L6_8)
    (h8 : CriticalFK.S08.P5_9)
    (h9 : CriticalFK.S44.Q13_chart)
    (h10 : CriticalFK.S44.Q13_fresh)
    (h11 : CriticalFK.S44.Q13_transport)
    (h12 : CriticalFK.S44.CritMap_exists)
    (h13 : CriticalFK.S44.Q13_trunk)
    (h14 : CriticalFK.S44.Q13_loops)
    (h15 : CriticalFK.S44.Q13_dense) :
    CriticalFK.P1550.PatchPools :=
  (@CriticalFK.P1550.PatchPools_plan h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (@CriticalFK.P1894.Gap2_of h2 h3 h4 h5 h6 h9 h10 h11 h12 h13 h14 h15) (@CriticalFK.P1897.Gap5_of h2 h3 h4 h5 h6 h7 h9 h10 h11 h12 h13 h14 h15) (@CriticalFK.P1898.Gap6_of h3 h6 h7) (@CriticalFK.P2033.Gap1_of h2 h3 h6 h8) (@CriticalFK.P2034.Gap2_of h3 h6 h7) CriticalFK.P2035.Gap3_of)

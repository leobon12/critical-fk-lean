import CriticalFK.P1862Plan
import CriticalFK.P1900
import CriticalFK.P1901
import CriticalFK.P1902Few
import CriticalFK.P1903
import CriticalFK.P1904
import CriticalFK.P1905

/-! What the scene shows of the tree (`P1832.Gap5`): all six pieces of `P1862Plan` put in. -/
namespace CriticalFK.P1862

theorem Gap5_of (hC : CriticalFK.S02.CLE4SphereLaw) (hL : CriticalFK.S04.L4_4_limit) (h9 : CriticalFK.S08.P5_9)
    (h61 : CriticalFK.S10.P6_1) (hdisk : CriticalFK.S10.U6_1c_disk) (hrem : CriticalFK.S10.U6_1c_removal) (hs : CriticalFK.S43.U6_1a)
    (hsg : CriticalFK.S43.U6_1a_signs) (hs' : CriticalFK.S10.U6_1a) (h62 : CriticalFK.S10.U6_2a) (h65 : CriticalFK.S10.L6_5)
    (hl : CriticalFK.S10.P5_7_line) (ha : CriticalFK.S07.P5_7a) (h53 : CriticalFK.S44.P5_3) (hm : CriticalFK.S44.P5_3_mixed)
    (hd : CriticalFK.S44.Q13_dense) (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork) (hcm : CriticalFK.S44.CritMap_exists)
    (q1 : CriticalFK.S44.Q13_trunk) (q2 : CriticalFK.S44.Q13_loops) (q3 : CriticalFK.S44.Q13_meet)
    (q6 : CriticalFK.S44.CriticalReadout_measurable) (q7 : CriticalFK.S44.Q17_law) : CriticalFK.P1832.Gap5 :=
  Gap5_plan hC hL (P1900.Gap1_of hC h9 h61 hdisk hrem hs hsg) (P1901.Gap2_of hsg hC h61) (P1902.Gap3_of hC h61)
    (P1903.Gap4_of hl ha hm) (P1904.Gap5_of h53 hm hd hk hf) (P1905.Gap6_of hL hs' h62 h65 hl hcm ha q1 q2 q3 hd hk q6 q7)

end CriticalFK.P1862
#print axioms CriticalFK.P1862.Gap5_of

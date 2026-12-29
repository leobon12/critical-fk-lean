import CriticalFK.P2057

/-! `P1993.Gap4`, with the clause `ends` in `P1993.Sharp`. -/

theorem CriticalFK.P2057.Gap4_of (hJ : CriticalFK.S44.R_jumpNodes) (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired) (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) :
    CriticalFK.P1993.Gap4 :=
  CriticalFK.P2057.Gap4_of_ends (fun _ h => h.ends) hJ hC h6 h53 h53' h57 mixed dense clock

#print axioms CriticalFK.P2057.Gap4_of

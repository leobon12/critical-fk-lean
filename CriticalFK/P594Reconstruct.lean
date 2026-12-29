import CriticalFK.P560Close

/-! `P594.Gap7`: the same reconstruction with ONE map for surfaces of random and of exact size. -/
theorem CriticalFK.P594.PairReconstruct_closed (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) :
    CriticalFK.P594.PairReconstruct :=
  CriticalFK.P1791.PairReconstruct_plan CriticalFK.P1787.Gap1_of CriticalFK.P1788.Gap2_of CriticalFK.P1789.Gap3_of CriticalFK.P1790.Gap4_of
    (CriticalFK.P1806.FineTrees'_of k1 k2) (CriticalFK.P1692.Gap3_of k1 k2) CriticalFK.P1696.Gap7_of CriticalFK.P1697.Gap8_of
    CriticalFK.P560.Gap1_of_shared k1 k2 CriticalFK.P967.cut_borel CriticalFK.P967.readout_borel
#print axioms CriticalFK.P594.PairReconstruct_closed

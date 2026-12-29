import CriticalFK.P1791Main
import CriticalFK.P1787
import CriticalFK.P1788
import CriticalFK.P1789
import CriticalFK.P1790
import CriticalFK.P1806
import CriticalFK.P1692
import CriticalFK.P1696
import CriticalFK.P1697
import CriticalFK.P560Shared
import CriticalFK.P967Disks

/-! The cut of a stable chart determines the tree and the marks: `I01.TreeChartReconstruct`, from the finished pieces of P560 and P1695
(with the clause of P1791: source labels are at most 1). -/
theorem CriticalFK.P560.TreeChartReconstruct_of (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) :
    CriticalFK.I01.TreeChartReconstruct :=
  CriticalFK.P1791.TreeChartReconstruct_plan CriticalFK.P1787.Gap1_of CriticalFK.P1788.Gap2_of CriticalFK.P1789.Gap3_of CriticalFK.P1790.Gap4_of
    (CriticalFK.P1806.FineTrees'_of k1 k2) (CriticalFK.P1692.Gap3_of k1 k2) CriticalFK.P1696.Gap7_of CriticalFK.P1697.Gap8_of
    CriticalFK.P560.Gap1_of_shared k1 k2 CriticalFK.P967.cut_borel CriticalFK.P967.readout_borel
#print axioms CriticalFK.P560.TreeChartReconstruct_of

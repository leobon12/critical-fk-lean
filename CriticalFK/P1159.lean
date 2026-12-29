import CriticalFK.P1159Main
import CriticalFK.P1159Base
import CriticalFK.P1159Holes
import CriticalFK.P1159Marks
import CriticalFK.P1159Axes
import CriticalFK.P1159Nice
import CriticalFK.P1159Law
import CriticalFK.P594Plan

/-! P1159: `P594.Gap3`: whether a disk of the tree is a hole of a chart is decided by the limits. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1159
open I01

theorem fanHas_nice : FanHas Nice := fun _ _ _ _ _ _ _ hq hr s a n d => fan_nice hq hr s a n d

theorem FreeTree_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : FreeTree := fun _ _ _ hx =>
  (raw_has fanHas_nice nice_null h1 h3 hx.1.1).mono fun _ h => treeGood_of h

theorem UnitTree_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : UnitTree := fun _ _ _ _ hx =>
  (exact_has fanHas_nice nice_null h1 h3 hx.1).mono fun _ h => treeGood_of h

/-- **Gap3 of P594.** -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hB : CriticalFK.I01.ChartCutBorel)
    (hR : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.P594.Gap3 :=
  Gap3_from hB hR (FreeTree_of h1 h3) (UnitTree_of h1 h3) SeqBase_of HoleSweeps_of MarksOwn_of AxesOwn_of

end CriticalFK.P1159
#print axioms CriticalFK.P1159.Gap3_of

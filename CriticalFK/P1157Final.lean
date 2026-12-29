import CriticalFK.P1158Borel

/-! P1157: gap 1 of the plan of P594 for the corrected holes, from the two named Borel statements for blocks and cuts. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1157
open I01 P564 P594

theorem Gap1_of (hread : CriticalFK.I01.BlockReadoutBorel) (hcut : CriticalFK.I01.ChartCutBorel) :
    CriticalFK.P594.Gap1 := by
  intro c bound P r _ hr l
  have hj : Measurable fun w : PalmSample × MosaicMarks =>
      ((finitePrimary w.1 P (pairAreaUnit P),fun b => actualBlockPair c b w.1 P w.2 (r b),
        finiteChartCut c w.1 P w.2) : BlockJoint c) :=
    ((tree_measurable P).comp measurable_fst).prodMk
      ((measurable_pi_iff.2 fun b => hread.2 c b P (r b) (hr b)).prodMk (hcut c P))
  exact ⟨measurableSet_setOfPred.2 (((P1115.bounded_measurable c bound).comp measurable_snd).and
      (P1115.realized_measurable c P)), measurableSet_setOfPred.2 (P1158.isHole_measurable c P l),
    P1158.outRead_measurable hread hcut c P r hr l, diskSize_measurable l, hj⟩

end CriticalFK.P1157
#print axioms CriticalFK.P1157.Gap1_of

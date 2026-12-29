import CriticalFK.P591Plan
import CriticalFK.P599Close

/-! The charts of a surface are read from its input (the last sentence of Lemma 7.24): proved through `P599Close`. -/
namespace CriticalFK.P591

theorem ChartsFromInput_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hT : CriticalFK.S02.T1_1)
    (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.I01.ChartCutBorel)
    (h7 : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.I01.ChartsFromInput :=
  P599.ChartsFromInput_of h1 h3 hT hC h9 h6 h7

end CriticalFK.P591
#print axioms CriticalFK.P591.ChartsFromInput_of

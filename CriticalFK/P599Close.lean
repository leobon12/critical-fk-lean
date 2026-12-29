import CriticalFK.P599Plan
import CriticalFK.P1468
import CriticalFK.P1469
import CriticalFK.P1470
import CriticalFK.P1471
import CriticalFK.P1472Plan
import CriticalFK.P1473
import CriticalFK.P1842
import CriticalFK.P1843
import CriticalFK.P1844
import CriticalFK.P1847
import CriticalFK.P1848
import CriticalFK.P1866
import CriticalFK.P1867
import CriticalFK.K14Pieces

/-! Lemma 7.24 for families of blocks: all seven pieces of `P599Plan` put in (Gap8, for the clause `PiecesNear` of `BlockProtects`: `K14Pieces`). -/
namespace CriticalFK.P599

theorem Gap5_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hT : CriticalFK.S02.T1_1)
    (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P599.Gap5 :=
  P1472.Gap5_plan hC (P1842.Gap1_of hC h9) (P1843.Gap2_of h1 h3 hT hC h9) (P1844.Gap3_of h1 h3) (P1847.Gap6_of h1 h3)
    (P1848.Gap7_of h1 h3) (P1866.Gap1_of h1 h3) (P1867.Gap2_of h1 h3)

/-- The charts of a surface are read from its input. -/
theorem ChartsFromInput_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hT : CriticalFK.S02.T1_1)
    (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.I01.ChartCutBorel)
    (h7 : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.I01.ChartsFromInput :=
  ChartsFromInput_plan (P1468.Gap1_of h1 h3) (P1469.Gap2_of h1 h3) (P1470.Gap3_of h1 h3) (P1471.Gap4_of h1 h3)
    (Gap5_of h1 h3 hT hC h9) (P1473.Gap6_of h1 h3 hT h9) (K14.P599Gap8 h1 h3 hT hC h9) h6 h7

/-- Lemma 7.24 for families. -/
theorem T7_24_family_actual_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hT : CriticalFK.S02.T1_1)
    (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (k1 : CriticalFK.I01.P7_23_actual)
    (k2 : CriticalFK.I01.L7_20_kernels_actual) (k3 : CriticalFK.I01.L7_20_readout_actual)
    (k4 : CriticalFK.I01.SurfaceBlockExtractionExists) (k5 : CriticalFK.I01.FieldInputMeasurable)
    (h6 : CriticalFK.I01.ChartCutBorel) (h7 : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.I01.T7_24_family_actual :=
  T7_24_family_actual_plan k1 k2 k3 k4 k5 h6 h7 (P1468.Gap1_of h1 h3) (P1469.Gap2_of h1 h3) (P1470.Gap3_of h1 h3)
    (P1471.Gap4_of h1 h3) (Gap5_of h1 h3 hT hC h9) (P1473.Gap6_of h1 h3 hT h9) (K14.P599Gap8 h1 h3 hT hC h9)

end CriticalFK.P599
#print axioms CriticalFK.P599.ChartsFromInput_of
#print axioms CriticalFK.P599.T7_24_family_actual_of

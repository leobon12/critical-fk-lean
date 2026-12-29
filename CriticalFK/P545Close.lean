import CriticalFK.P1999
import CriticalFK.P1948Users
import CriticalFK.P2000Last
import CriticalFK.P1949
import CriticalFK.P1950
import CriticalFK.P1767
import CriticalFK.P1586Plan
import CriticalFK.P589Surface
import CriticalFK.P545Plan
import CriticalFK.P1433

/-! P545 (K18): the wall step `P545.Gap1` and Lemma 8.8 for ordinary extractions. In the theorems `_of` the first hypothesis is the piece `P1948.Gap1`, in `_closed` its proof `P1999.Gap1_of` is put in; everything else is a named earlier statement. The clause of K13 on the exploration is `P589.surface_explored`. -/
namespace CriticalFK.P545

/-- **The wall step `P545.Gap1`** (P1432): locality inside a whole wall, from `P1948.Gap1` and named earlier statements. -/
theorem Wall_of
    (g : CriticalFK.P1948.Gap1) (hTreeExists : CriticalFK.S48.TreeExists) (hFanTheorem : CriticalFK.S48.FanTheorem) (hT1_1 : CriticalFK.S02.T1_1)
    (hP5_9 : CriticalFK.S08.P5_9) (hChartsFromInput : CriticalFK.I01.ChartsFromInput) (hPrimaryExtractionExists : CriticalFK.I01.PrimaryExtractionExists)
    (hMosaicLimitsExist : CriticalFK.I01.MosaicLimitsExist) (hL7_15_readers : CriticalFK.I01.L7_15_readers) (hL7_15_dense_actual : CriticalFK.I01.L7_15_dense_actual)
    (hU7_4_factorization_actual : CriticalFK.I01.U7_4_factorization_actual) (hL7_16_actual : CriticalFK.I01.L7_16_actual)
    (hCompletionLimitExists : CriticalFK.I01.CompletionLimitExists) (hE7_2_embedded_actual : CriticalFK.I01.E7_2_embedded_actual)
    (hCLE4SphereLaw : CriticalFK.S02.CLE4SphereLaw) (hP6_1 : CriticalFK.S10.P6_1) (hU6_1a_signs : CriticalFK.S43.U6_1a_signs) (hR_jumpNodes : CriticalFK.S44.R_jumpNodes)
    (hWholePlaneMobius : CriticalFK.S43.WholePlaneMobius) (hP5_3 : CriticalFK.S44.P5_3) (hQ13_loops : CriticalFK.S44.Q13_loops) (hQ13_meet : CriticalFK.S44.Q13_meet)
    (hQ13_dense : CriticalFK.S44.Q13_dense) (hQ17_clock : CriticalFK.S44.Q17_clock) (hQ13_layer : CriticalFK.S44.Q13_layer) (hQ13_chart : CriticalFK.S44.Q13_chart)
    (hQ13_fresh : CriticalFK.S44.Q13_fresh) (hQ13_transport : CriticalFK.S44.Q13_transport) (hCritMap_exists : CriticalFK.S44.CritMap_exists)
    (hQ13_trunk : CriticalFK.S44.Q13_trunk) (hSurfaceBlockExtractionExists : CriticalFK.I01.SurfaceBlockExtractionExists)
    (hFieldInputMeasurable : CriticalFK.I01.FieldInputMeasurable) :
    CriticalFK.P545.Gap1 := by
  have k1 : P1948.Readout := P2000.Readout_last g hTreeExists hFanTheorem hT1_1 hP5_9 hChartsFromInput
  have k2 : P1768.Gap2 := P1949.Gap2_of hTreeExists hFanTheorem hPrimaryExtractionExists hMosaicLimitsExist hL7_15_readers hL7_15_dense_actual hU7_4_factorization_actual
    hL7_16_actual hCompletionLimitExists hE7_2_embedded_actual
  have k3 : P1768.Gap3 := P1950.Gap3_of hCLE4SphereLaw hP5_9 hP6_1 hU6_1a_signs hR_jumpNodes (fun _ _ _ hx => P589.surface_explored hx)
  have k4 : K13.InteriorContents := P1767.InteriorContents_of hT1_1 hCLE4SphereLaw hP5_9 hP6_1 hU6_1a_signs hWholePlaneMobius hP5_3 hQ13_loops hQ13_meet hQ13_dense
    hQ17_clock hR_jumpNodes hQ13_layer hQ13_chart hQ13_fresh hQ13_transport hCritMap_exists hQ13_trunk hTreeExists hFanTheorem
  have k5 : P1586.Gap1 := fun Ω _ x hx => k4 Ω x hx (P589.surface_explored hx)
  exact P1948.SharedWall_repaired k1 k2 k3 k5 hSurfaceBlockExtractionExists hChartsFromInput hFieldInputMeasurable hTreeExists hFanTheorem hPrimaryExtractionExists
    hMosaicLimitsExist hT1_1 hP5_9

/-- The same with the proof of `P1948.Gap1` (`P1999.Gap1_of`) put in: only named earlier statements stay. -/
theorem Wall_closed
    (hTreeExists : CriticalFK.S48.TreeExists) (hFanTheorem : CriticalFK.S48.FanTheorem) (hT1_1 : CriticalFK.S02.T1_1) (hP5_9 : CriticalFK.S08.P5_9)
    (hChartsFromInput : CriticalFK.I01.ChartsFromInput) (hPrimaryExtractionExists : CriticalFK.I01.PrimaryExtractionExists)
    (hMosaicLimitsExist : CriticalFK.I01.MosaicLimitsExist) (hL7_15_readers : CriticalFK.I01.L7_15_readers) (hL7_15_dense_actual : CriticalFK.I01.L7_15_dense_actual)
    (hU7_4_factorization_actual : CriticalFK.I01.U7_4_factorization_actual) (hL7_16_actual : CriticalFK.I01.L7_16_actual)
    (hCompletionLimitExists : CriticalFK.I01.CompletionLimitExists) (hE7_2_embedded_actual : CriticalFK.I01.E7_2_embedded_actual)
    (hCLE4SphereLaw : CriticalFK.S02.CLE4SphereLaw) (hP6_1 : CriticalFK.S10.P6_1) (hU6_1a_signs : CriticalFK.S43.U6_1a_signs) (hR_jumpNodes : CriticalFK.S44.R_jumpNodes)
    (hWholePlaneMobius : CriticalFK.S43.WholePlaneMobius) (hP5_3 : CriticalFK.S44.P5_3) (hQ13_loops : CriticalFK.S44.Q13_loops) (hQ13_meet : CriticalFK.S44.Q13_meet)
    (hQ13_dense : CriticalFK.S44.Q13_dense) (hQ17_clock : CriticalFK.S44.Q17_clock) (hQ13_layer : CriticalFK.S44.Q13_layer) (hQ13_chart : CriticalFK.S44.Q13_chart)
    (hQ13_fresh : CriticalFK.S44.Q13_fresh) (hQ13_transport : CriticalFK.S44.Q13_transport) (hCritMap_exists : CriticalFK.S44.CritMap_exists)
    (hQ13_trunk : CriticalFK.S44.Q13_trunk) (hSurfaceBlockExtractionExists : CriticalFK.I01.SurfaceBlockExtractionExists)
    (hFieldInputMeasurable : CriticalFK.I01.FieldInputMeasurable) :
    CriticalFK.P545.Gap1 := by
  exact P545.Wall_of P1999.Gap1_of hTreeExists hFanTheorem hT1_1 hP5_9 hChartsFromInput hPrimaryExtractionExists hMosaicLimitsExist hL7_15_readers hL7_15_dense_actual
    hU7_4_factorization_actual hL7_16_actual hCompletionLimitExists hE7_2_embedded_actual hCLE4SphereLaw hP6_1 hU6_1a_signs hR_jumpNodes hWholePlaneMobius hP5_3 hQ13_loops
    hQ13_meet hQ13_dense hQ17_clock hQ13_layer hQ13_chart hQ13_fresh hQ13_transport hCritMap_exists hQ13_trunk hSurfaceBlockExtractionExists hFieldInputMeasurable

/-- **Lemma 8.8 for ordinary extractions** from `P1948.Gap1` and named earlier statements. -/
theorem L8_8_ordinary_actual_of
    (g : CriticalFK.P1948.Gap1) (hTreeExists : CriticalFK.S48.TreeExists) (hFanTheorem : CriticalFK.S48.FanTheorem) (hT1_1 : CriticalFK.S02.T1_1)
    (hP5_9 : CriticalFK.S08.P5_9) (hChartsFromInput : CriticalFK.I01.ChartsFromInput) (hPrimaryExtractionExists : CriticalFK.I01.PrimaryExtractionExists)
    (hMosaicLimitsExist : CriticalFK.I01.MosaicLimitsExist) (hL7_15_readers : CriticalFK.I01.L7_15_readers) (hL7_15_dense_actual : CriticalFK.I01.L7_15_dense_actual)
    (hU7_4_factorization_actual : CriticalFK.I01.U7_4_factorization_actual) (hL7_16_actual : CriticalFK.I01.L7_16_actual)
    (hCompletionLimitExists : CriticalFK.I01.CompletionLimitExists) (hE7_2_embedded_actual : CriticalFK.I01.E7_2_embedded_actual)
    (hCLE4SphereLaw : CriticalFK.S02.CLE4SphereLaw) (hP6_1 : CriticalFK.S10.P6_1) (hU6_1a_signs : CriticalFK.S43.U6_1a_signs) (hR_jumpNodes : CriticalFK.S44.R_jumpNodes)
    (hWholePlaneMobius : CriticalFK.S43.WholePlaneMobius) (hP5_3 : CriticalFK.S44.P5_3) (hQ13_loops : CriticalFK.S44.Q13_loops) (hQ13_meet : CriticalFK.S44.Q13_meet)
    (hQ13_dense : CriticalFK.S44.Q13_dense) (hQ17_clock : CriticalFK.S44.Q17_clock) (hQ13_layer : CriticalFK.S44.Q13_layer) (hQ13_chart : CriticalFK.S44.Q13_chart)
    (hQ13_fresh : CriticalFK.S44.Q13_fresh) (hQ13_transport : CriticalFK.S44.Q13_transport) (hCritMap_exists : CriticalFK.S44.CritMap_exists)
    (hQ13_trunk : CriticalFK.S44.Q13_trunk) (hSurfaceBlockExtractionExists : CriticalFK.I01.SurfaceBlockExtractionExists)
    (hFieldInputMeasurable : CriticalFK.I01.FieldInputMeasurable) (hU6_1b : CriticalFK.S10.U6_1b) (hU6_1h : CriticalFK.S10.U6_1h)
    (hOrdinarySurfaceCompanion : CriticalFK.I01.OrdinarySurfaceCompanion) (hP8_7_actual : CriticalFK.I01.P8_7_actual) (hL7_26_actual : CriticalFK.I01.L7_26_actual)
    (hWholeWallExhaustion : CriticalFK.I01.WholeWallExhaustion) :
    CriticalFK.I01.L8_8_ordinary_actual := by
  have k1 : P545.Gap1 := P545.Wall_of g hTreeExists hFanTheorem hT1_1 hP5_9 hChartsFromInput hPrimaryExtractionExists hMosaicLimitsExist hL7_15_readers
    hL7_15_dense_actual hU7_4_factorization_actual hL7_16_actual hCompletionLimitExists hE7_2_embedded_actual hCLE4SphereLaw hP6_1 hU6_1a_signs hR_jumpNodes
    hWholePlaneMobius hP5_3 hQ13_loops hQ13_meet hQ13_dense hQ17_clock hQ13_layer hQ13_chart hQ13_fresh hQ13_transport hCritMap_exists hQ13_trunk
    hSurfaceBlockExtractionExists hFieldInputMeasurable
  have k2 : P545.Gap2 := P1433.Gap2_of
  exact P545.L8_8_ordinary_actual_plan k1 k2 hCLE4SphereLaw hU6_1b hU6_1h hOrdinarySurfaceCompanion hP8_7_actual hL7_26_actual hWholeWallExhaustion hP5_9 hP6_1

/-- The same with the proof of `P1948.Gap1` (`P1999.Gap1_of`) put in: only named earlier statements stay. -/
theorem L8_8_ordinary_actual_closed
    (hTreeExists : CriticalFK.S48.TreeExists) (hFanTheorem : CriticalFK.S48.FanTheorem) (hT1_1 : CriticalFK.S02.T1_1) (hP5_9 : CriticalFK.S08.P5_9)
    (hChartsFromInput : CriticalFK.I01.ChartsFromInput) (hPrimaryExtractionExists : CriticalFK.I01.PrimaryExtractionExists)
    (hMosaicLimitsExist : CriticalFK.I01.MosaicLimitsExist) (hL7_15_readers : CriticalFK.I01.L7_15_readers) (hL7_15_dense_actual : CriticalFK.I01.L7_15_dense_actual)
    (hU7_4_factorization_actual : CriticalFK.I01.U7_4_factorization_actual) (hL7_16_actual : CriticalFK.I01.L7_16_actual)
    (hCompletionLimitExists : CriticalFK.I01.CompletionLimitExists) (hE7_2_embedded_actual : CriticalFK.I01.E7_2_embedded_actual)
    (hCLE4SphereLaw : CriticalFK.S02.CLE4SphereLaw) (hP6_1 : CriticalFK.S10.P6_1) (hU6_1a_signs : CriticalFK.S43.U6_1a_signs) (hR_jumpNodes : CriticalFK.S44.R_jumpNodes)
    (hWholePlaneMobius : CriticalFK.S43.WholePlaneMobius) (hP5_3 : CriticalFK.S44.P5_3) (hQ13_loops : CriticalFK.S44.Q13_loops) (hQ13_meet : CriticalFK.S44.Q13_meet)
    (hQ13_dense : CriticalFK.S44.Q13_dense) (hQ17_clock : CriticalFK.S44.Q17_clock) (hQ13_layer : CriticalFK.S44.Q13_layer) (hQ13_chart : CriticalFK.S44.Q13_chart)
    (hQ13_fresh : CriticalFK.S44.Q13_fresh) (hQ13_transport : CriticalFK.S44.Q13_transport) (hCritMap_exists : CriticalFK.S44.CritMap_exists)
    (hQ13_trunk : CriticalFK.S44.Q13_trunk) (hSurfaceBlockExtractionExists : CriticalFK.I01.SurfaceBlockExtractionExists)
    (hFieldInputMeasurable : CriticalFK.I01.FieldInputMeasurable) (hU6_1b : CriticalFK.S10.U6_1b) (hU6_1h : CriticalFK.S10.U6_1h)
    (hOrdinarySurfaceCompanion : CriticalFK.I01.OrdinarySurfaceCompanion) (hP8_7_actual : CriticalFK.I01.P8_7_actual) (hL7_26_actual : CriticalFK.I01.L7_26_actual)
    (hWholeWallExhaustion : CriticalFK.I01.WholeWallExhaustion) :
    CriticalFK.I01.L8_8_ordinary_actual := by
  exact P545.L8_8_ordinary_actual_of P1999.Gap1_of hTreeExists hFanTheorem hT1_1 hP5_9 hChartsFromInput hPrimaryExtractionExists hMosaicLimitsExist hL7_15_readers
    hL7_15_dense_actual hU7_4_factorization_actual hL7_16_actual hCompletionLimitExists hE7_2_embedded_actual hCLE4SphereLaw hP6_1 hU6_1a_signs hR_jumpNodes
    hWholePlaneMobius hP5_3 hQ13_loops hQ13_meet hQ13_dense hQ17_clock hQ13_layer hQ13_chart hQ13_fresh hQ13_transport hCritMap_exists hQ13_trunk
    hSurfaceBlockExtractionExists hFieldInputMeasurable hU6_1b hU6_1h hOrdinarySurfaceCompanion hP8_7_actual hL7_26_actual hWholeWallExhaustion

end CriticalFK.P545
#print axioms CriticalFK.P545.Wall_of
#print axioms CriticalFK.P545.Wall_closed
#print axioms CriticalFK.P545.L8_8_ordinary_actual_of
#print axioms CriticalFK.P545.L8_8_ordinary_actual_closed

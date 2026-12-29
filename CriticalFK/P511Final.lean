import CriticalFK.P1261
import CriticalFK.P1262
import CriticalFK.P1263
import CriticalFK.P1264
import CriticalFK.P1265Extraction
import CriticalFK.P1266
import CriticalFK.P1267
import CriticalFK.P1268
import CriticalFK.P511Plan

/-! The plan P511 with all its pieces put in. -/

theorem CriticalFK.P511.L10_12_extraction_actual_of
    (h1 : CriticalFK.I01.MainRawAdmissible) :
    CriticalFK.I01.L10_12_extraction_actual :=
  (@CriticalFK.P511.L10_12_extraction_actual_plan CriticalFK.P1261.Gap1_of CriticalFK.P1262.Gap2_of CriticalFK.P1263.Gap3_of CriticalFK.P1264.Gap4_of CriticalFK.P1265.Gap5_of h1)

theorem CriticalFK.P511.MainTangentExtractionExists_of
    (h1 : CriticalFK.I01.MainRawAdmissible) :
    CriticalFK.I01.MainTangentExtractionExists :=
  (@CriticalFK.P511.MainTangentExtractionExists_plan CriticalFK.P1261.Gap1_of CriticalFK.P1262.Gap2_of CriticalFK.P1263.Gap3_of CriticalFK.P1264.Gap4_of CriticalFK.P1265.Gap5_of h1)

theorem CriticalFK.P511.L10_12_stationarity_actual_of :
    CriticalFK.I01.L10_12_stationarity_actual :=
  (@CriticalFK.P511.L10_12_stationarity_actual_plan CriticalFK.P1266.Gap6_of CriticalFK.P1267.Gap7_of CriticalFK.P1268.Gap8_of)

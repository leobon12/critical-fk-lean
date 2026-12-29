import CriticalFK.P508Plan
import CriticalFK.P1253
import CriticalFK.P1254
import CriticalFK.P1255
import CriticalFK.P1256
import CriticalFK.P1259Final
import CriticalFK.P1260Final

/-! P508: three of its four steps from the finished pieces P1253 to P1256, P1259, P1260. Only `I01.U10_10_trunks` (pieces 5 and 6) is open. -/
theorem CriticalFK.P508.TrunkRealization_of (hD : CriticalFK.I01.DiskEncoding) (hF : CriticalFK.I01.FiniteFanRealization)
    (hG : CriticalFK.I01.SegmentGeometryRealization) : CriticalFK.I01.TrunkRealization :=
  CriticalFK.P508.TrunkRealization_plan CriticalFK.P1253.Gap1_of CriticalFK.P1254.Gap2_of hD hF hG

theorem CriticalFK.P508.EndpointReadersMeasurable_of (hD : CriticalFK.I01.DiskEncoding) : CriticalFK.I01.EndpointReadersMeasurable :=
  CriticalFK.P508.EndpointReadersMeasurable_plan CriticalFK.P1255.Gap3_of CriticalFK.P1256.Gap4_of hD

theorem CriticalFK.P508.U10_10_approximation_of (h1 : CriticalFK.S09.C5_19) (h2 : CriticalFK.S09.IntrinsicLengthCorrect) (h3 : CriticalFK.S02.T1_1)
    (h4 : CriticalFK.S08.P5_9) (h5 : CriticalFK.I01.E9_13_actual) (hL : CriticalFK.I01.L10_3) (hP : CriticalFK.S19.P10_6)
    (hJ : CriticalFK.S19.L10_7) (hT : CriticalFK.I01.U10_10_trunks) : CriticalFK.I01.U10_10_approximation :=
  CriticalFK.P508.U10_10_approximation_plan (CriticalFK.P1259.Gap7_of h1 h2 h3 h4) (CriticalFK.P1260.Gap8_of h1 h2 h3 h4 h5) hL hP hJ hT

#print axioms CriticalFK.P508.TrunkRealization_of
#print axioms CriticalFK.P508.EndpointReadersMeasurable_of
#print axioms CriticalFK.P508.U10_10_approximation_of

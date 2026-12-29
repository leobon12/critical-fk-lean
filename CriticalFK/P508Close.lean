import CriticalFK.P508Plan
import CriticalFK.P1257Close
import CriticalFK.P1258Close

/-! `I01.U10_10_trunks` (U10.10, balanced trunks) from the finished pieces of P508. -/

theorem CriticalFK.P508.U10_10_trunks_of (h1 : CriticalFK.S09.C5_19) (h2 : CriticalFK.S09.IntrinsicLengthCorrect)
    (h3 : CriticalFK.S02.T1_1) (h4 : CriticalFK.S08.P5_9) (h5 : CriticalFK.I01.E9_13_actual) (hU : CriticalFK.I01.U9_6c)
    (hL : CriticalFK.I01.L10_4) (hR : CriticalFK.I01.U10_10_recurrence_real) (hT : CriticalFK.S19.U10_10_terminal)
    (hP : CriticalFK.S19.P10_6) (hB : CriticalFK.I01.BadTimeBound_close) (hJ : CriticalFK.S19.L10_7)
    (hE : CriticalFK.S19.U10_8_parameters) (hG : CriticalFK.I01.TrunkRealization) : CriticalFK.I01.U10_10_trunks :=
  CriticalFK.P508.U10_10_trunks_plan (CriticalFK.P1257.Gap5_of h1 h2 h3 h4 h5 hU) (CriticalFK.P1258.Gap6_of h1 h2 h3 h4 h5 hU)
    hL hR hT hP hB hJ hE hG
#print axioms CriticalFK.P508.U10_10_trunks_of

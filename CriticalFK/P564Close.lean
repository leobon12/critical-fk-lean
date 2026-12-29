import CriticalFK.P564Ready
import CriticalFK.P1192Final

/-! **Lemma 7.4, nuisance data** (`I01.U7_4_nuisance_actual`): the six parts of the plan P564 are proved (P1189, P1190, P1191, P1192, P1193, P2120). -/

theorem CriticalFK.P564.U7_4_nuisance_actual_of (hf : CriticalFK.I01.FiniteFanRealization) (hr : CriticalFK.I01.BlockReadoutBorel) (hcb : CriticalFK.I01.ChartCutBorel)
    (hmf : CriticalFK.I01.ChartMarkingFinite) (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem) (h16 : CriticalFK.I01.L7_16_actual)
    (hc : CriticalFK.I01.CompletionLimitExists) : CriticalFK.I01.U7_4_nuisance_actual :=
  CriticalFK.P564.nuisance_from hf hr hcb hmf t f (CriticalFK.P1192.Gap4_of hr hcb hmf t f h16 hc)

#print axioms CriticalFK.P564.U7_4_nuisance_actual_of

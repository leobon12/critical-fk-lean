import CriticalFK.P564Plan
import CriticalFK.P1189
import CriticalFK.P1190Final
import CriticalFK.P1191Final
import CriticalFK.P1193Final
import CriticalFK.P2120Fair

/-! Lemma 7.4, nuisance data: everything except the state after the exploration (`P564.Gap4`, plan P1192). -/

theorem CriticalFK.P564.nuisance_from (hf : CriticalFK.I01.FiniteFanRealization) (hr : CriticalFK.I01.BlockReadoutBorel) (hcb : CriticalFK.I01.ChartCutBorel)
    (hmf : CriticalFK.I01.ChartMarkingFinite) (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem) (g4 : CriticalFK.P564.Gap4) :
    CriticalFK.I01.U7_4_nuisance_actual :=
  CriticalFK.P564.U7_4_nuisance_actual_of_gaps hf hr hcb hmf CriticalFK.P1189.Gap1_of (CriticalFK.P1190.Gap2_of t f) (CriticalFK.P1191.Gap3_of t f hcb) g4 (CriticalFK.P1193.Gap5_of t)
    CriticalFK.P2120.Gap6_of

#print axioms CriticalFK.P564.nuisance_from

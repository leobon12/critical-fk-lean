import CriticalFK.I01StatementsPrimary
import CriticalFK.I01StatementsBlockExtraction
import CriticalFK.I01StatementsCoupling
import CriticalFK.S48StatementsStep
import CriticalFK.S48StatementsFan
import CriticalFK.I01StatementsActualDensity
import CriticalFK.P564Close

/-! K20: Lemma 7.4, nuisance data.
Open pieces left: . -/
open CriticalFK in
theorem CriticalFK.K20.U7_4_nuisance_from
    (s1 : CriticalFK.I01.BlockReadoutBorel) (s2 : CriticalFK.I01.ChartCutBorel) (s3 : CriticalFK.I01.ChartMarkingFinite)
    (s4 : CriticalFK.I01.CompletionLimitExists) (s5 : CriticalFK.I01.FiniteFanRealization) (s6 : CriticalFK.I01.L7_16_actual)
    (s7 : CriticalFK.S48.FanTheorem) (s8 : CriticalFK.S48.TreeExists) :
    CriticalFK.I01.U7_4_nuisance_actual := by
  exact CriticalFK.P564.U7_4_nuisance_actual_of s5 s1 s2 s3 s8 s7 s6 s4

#print axioms CriticalFK.K20.U7_4_nuisance_from

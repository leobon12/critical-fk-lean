import CriticalFK.P2110
import CriticalFK.P2136
import CriticalFK.P2080
import CriticalFK.P2103

/-! Order of the cuts of twin charts: the three facts about one surface are proved (P2136, P2080, P2103). -/

theorem CriticalFK.P2110.Gap1_of (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem)
    (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P2069.Gap1 :=
  CriticalFK.P2110.clock_near hi hT hF (CriticalFK.P2136.Gap2_of hT hF) (CriticalFK.P2080.Gap3_of hT hF hC h9) (CriticalFK.P2103.Gap1_of hT hF hC h9)

#print axioms CriticalFK.P2110.Gap1_of

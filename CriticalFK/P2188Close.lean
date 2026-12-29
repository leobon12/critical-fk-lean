import CriticalFK.P2187
import CriticalFK.P2188

/-! P2188: `P2114.Gap5` from the finished `P2114.Gap4` (P2187). -/
theorem CriticalFK.P2188.Gap5_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P2114.Gap5 :=
  CriticalFK.P2188.Gap5_of_limits hT hF hC h9 (CriticalFK.P2187.Gap4_of hT hF)
#print axioms CriticalFK.P2188.Gap5_of

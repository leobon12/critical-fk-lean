import CriticalFK.P597Plan
import CriticalFK.P882
import CriticalFK.P883
import CriticalFK.P884
import CriticalFK.P885

/-! Lemma 7.21 for the actual references: the plan of P597 with its first four pieces, all proved. -/
theorem CriticalFK.P597.L7_21_actual_of (hg : CriticalFK.S13.U7_4_gaussian) : CriticalFK.I01.L7_21_actual :=
  CriticalFK.P597.L7_21_actual_plan CriticalFK.P882.Gap1_of CriticalFK.P883.Gap2_of CriticalFK.P884.Gap3_of CriticalFK.P885.Gap4_of hg
#print axioms CriticalFK.P597.L7_21_actual_of

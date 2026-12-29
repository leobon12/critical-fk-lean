import CriticalFK.P1498
import CriticalFK.P1499
import CriticalFK.P1500
import CriticalFK.P1501Ring
import CriticalFK.P1502
import CriticalFK.P1503Assemble
import CriticalFK.P1504

/-! Lemma 10.15 for actual maps: all pieces put in. The sixth piece of the plan was false for records with two equal chunks; `P1503.L10_15_actual_plan` goes around it with the repaired reading `P1503.GainReading_of`. -/

theorem CriticalFK.P578.L10_15_actual_of : CriticalFK.I01.L10_15_actual :=
  CriticalFK.P1503.L10_15_actual_plan CriticalFK.P1498.Gap1_of CriticalFK.P1499.Gap2_of CriticalFK.P1500.Gap3_of
    CriticalFK.P1501.Gap4_of CriticalFK.P1502.Gap5_of CriticalFK.P1504.Gap7_of

#print axioms CriticalFK.P578.L10_15_actual_of

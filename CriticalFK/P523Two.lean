import CriticalFK.P523Plan
import CriticalFK.P1414
import CriticalFK.P1415

/-! Two goals of the plan P523 need only the pieces 1 and 2, which are proved. -/
theorem CriticalFK.P523.E9_12_of (hin : CriticalFK.I01.OrdinaryExtractionInput) (hc : CriticalFK.I01.OrdinarySurfaceCompanion)
    (h7 : CriticalFK.I01.P9_7) : CriticalFK.I01.E9_12 :=
  CriticalFK.P523.E9_12_plan (CriticalFK.P1414.Gap1_of hin hc) (CriticalFK.P1415.Gap2_of h7 hin hc)

theorem CriticalFK.P523.U9_6a_of (hin : CriticalFK.I01.OrdinaryExtractionInput) (hc : CriticalFK.I01.OrdinarySurfaceCompanion)
    (h7 : CriticalFK.I01.P9_7) : CriticalFK.I01.U9_6a :=
  CriticalFK.P523.U9_6a_plan (CriticalFK.P1414.Gap1_of hin hc) (CriticalFK.P1415.Gap2_of h7 hin hc)
#print axioms CriticalFK.P523.E9_12_of
#print axioms CriticalFK.P523.U9_6a_of

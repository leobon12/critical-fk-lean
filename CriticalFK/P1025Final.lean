import CriticalFK.P1025Plan
import CriticalFK.P1089
import CriticalFK.P1090Main
import CriticalFK.P1091

/-! The plan P1025 with all its pieces put in. -/

theorem CriticalFK.P1025.Gap11_of
    (h1 : CriticalFK.S02.CLE4SphereLaw) :
    CriticalFK.P801.Gap11 :=
  (@CriticalFK.P1025.Gap11_plan h1 CriticalFK.P1089.Gap1_of CriticalFK.P1090.Gap2_of CriticalFK.P1091.Gap3_of)

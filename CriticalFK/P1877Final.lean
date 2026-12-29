import CriticalFK.P1877Plan
import CriticalFK.P1951Scene
import CriticalFK.P1952
import CriticalFK.P1953Main
import CriticalFK.P1954Main

/-! The plan P1877 with all its pieces put in. -/

theorem CriticalFK.P1877.Gap8_of :
    CriticalFK.H20.Gap8 :=
  (@CriticalFK.P1877.Gap8_plan CriticalFK.P1951.Gap1_of CriticalFK.P1952.Gap2_of CriticalFK.P1953.Gap3_of CriticalFK.P1954.Gap4_of)

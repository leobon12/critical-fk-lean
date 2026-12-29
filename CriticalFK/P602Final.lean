import CriticalFK.P602Plan
import CriticalFK.P707
import CriticalFK.P708
import CriticalFK.P709Coordinates
import CriticalFK.P710

/-! The plan P602 with all its pieces put in. -/

theorem CriticalFK.P602.E1_twoEnded_of :
    CriticalFK.S49.E1_twoEnded :=
  (@CriticalFK.P602.E1_twoEnded_plan CriticalFK.P707.Gap1_of CriticalFK.P708.Gap2_of)

theorem CriticalFK.P602.E5_sphere_of
    (h1 : CriticalFK.S01.P2_6_ends) :
    CriticalFK.S49.E5_sphere :=
  (@CriticalFK.P602.E5_sphere_plan CriticalFK.P709.Gap3_of CriticalFK.P710.Gap4_of h1)

import CriticalFK.P605Plan
import CriticalFK.P785
import CriticalFK.P786
import CriticalFK.P787
import CriticalFK.P788
import CriticalFK.P789
import CriticalFK.P790

/-! The plan P605 with all its pieces put in. -/

theorem CriticalFK.P605.E1_sphere_of :
    CriticalFK.S49.E1_sphere :=
  (@CriticalFK.P605.E1_sphere_plan CriticalFK.P785.Gap1_of CriticalFK.P786.Gap2_of CriticalFK.P787.Gap3_of CriticalFK.P788.Gap4_of CriticalFK.P789.Gap5_of CriticalFK.P790.Gap6_of)

import CriticalFK.P621Plan
import CriticalFK.P758
import CriticalFK.P759
import CriticalFK.P760
import CriticalFK.P761Lift
import CriticalFK.P762
import CriticalFK.P763

/-! The plan P621 with all its pieces put in. -/

theorem CriticalFK.P621.E5_disk_of :
    CriticalFK.S49.E5_disk :=
  (@CriticalFK.P621.E5_disk_plan CriticalFK.P758.Gap1_of CriticalFK.P759.Gap2_of)

theorem CriticalFK.P621.E5_pair_of
    (h1 : CriticalFK.S49.E5_disk)
    (h2 : CriticalFK.S49.E3_area)
    (h3 : CriticalFK.S49.E1_marks)
    (h4 : CriticalFK.S43.NestedDisk)
    (h5 : CriticalFK.S08.P5_9e) :
    CriticalFK.S49.E5_pair :=
  (@CriticalFK.P621.E5_pair_plan CriticalFK.P760.Gap3_of CriticalFK.P761.Gap4_of CriticalFK.P762.Gap5_of CriticalFK.P763.Gap6_of h1 h2 h3 h4 h5)

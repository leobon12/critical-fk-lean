import CriticalFK.P1115
import CriticalFK.P1116Main
import CriticalFK.P1117Final
import CriticalFK.P1118Install
import CriticalFK.P562Plan
import CriticalFK.P562Probability
import CriticalFK.P562Scales

/-! The plan P562 with all its pieces put in. -/

theorem CriticalFK.P562.U7_4_density_atoms_actual_of
    (h1 : CriticalFK.S08.E5_1) :
    CriticalFK.I01.U7_4_density_atoms_actual :=
  (@CriticalFK.P562.U7_4_density_atoms_actual_plan CriticalFK.P1115.Gap1_of CriticalFK.P1116.Gap3_of CriticalFK.P1117.Gap4_of h1)

theorem CriticalFK.P562.U7_4_density_actual_of
    (h1 : CriticalFK.I01.U7_4_density_atoms_actual)
    (h2 : CriticalFK.I01.BlockReadoutBorel) :
    CriticalFK.I01.U7_4_density_actual :=
  (@CriticalFK.P562.U7_4_density_actual_plan CriticalFK.P1115.Gap1_of CriticalFK.P1118.Gap5_of h1 h2)

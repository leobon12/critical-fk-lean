import CriticalFK.P558Plan
import CriticalFK.P942
import CriticalFK.P945
import CriticalFK.P946
import CriticalFK.P947
import CriticalFK.P948
import CriticalFK.P949

/-! The plan P558 with all its pieces put in. -/

theorem CriticalFK.P558.L7_15_volume_actual_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem) :
    CriticalFK.I01.L7_15_volume_actual :=
  (@CriticalFK.P942.L7_15_volume_actual_of h1 h2)

theorem CriticalFK.P558.L7_15_birth_keys_actual_of :
    CriticalFK.I01.L7_15_birth_keys_actual :=
  (@CriticalFK.P558.L7_15_birth_keys_actual_plan CriticalFK.P945.Gap4_of CriticalFK.P946.Gap5_of CriticalFK.P947.Gap6_of)

theorem CriticalFK.P558.ScaleParameterActual_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem) :
    CriticalFK.I01.ScaleParameterActual :=
  (@CriticalFK.P558.ScaleParameterActual_plan CriticalFK.P948.Gap7_of (@CriticalFK.P949.Gap8_of h1 h2))

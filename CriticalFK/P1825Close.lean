import CriticalFK.P1825Plan
import CriticalFK.P1878
import CriticalFK.P1879
import CriticalFK.P1880
import CriticalFK.P1881
import CriticalFK.P1882

/-! The plan P1825 with its five pieces: `P559.Gap6`, `P559.Gap7`, `P887.Gap9`, `P887.Gap10`. -/
namespace CriticalFK.P1825

theorem Gap6_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P559.Gap6 :=
  Gap6_plan P1878.Gap1_of P1879.Gap2_of P1880.Gap3_of P1881.Gap4_of P1882.Gap5_of h1 h3

theorem Gap7_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P559.Gap7 :=
  Gap7_plan P1878.Gap1_of P1879.Gap2_of P1880.Gap3_of P1881.Gap4_of P1882.Gap5_of h1 h3

theorem Gap9_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hd : CriticalFK.I01.L7_15_dense_actual) :
    CriticalFK.P887.Gap9 :=
  Gap9_plan P1878.Gap1_of P1879.Gap2_of P1880.Gap3_of P1881.Gap4_of P1882.Gap5_of h1 h3 hd

theorem Gap10_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hd : CriticalFK.I01.L7_15_dense_actual) :
    CriticalFK.P887.Gap10 :=
  Gap10_plan P1878.Gap1_of P1879.Gap2_of P1880.Gap3_of P1881.Gap4_of P1882.Gap5_of h1 h3 hd

end CriticalFK.P1825
#print axioms CriticalFK.P1825.Gap10_of

import CriticalFK.P1823Plan
import CriticalFK.P1842
import CriticalFK.P1843
import CriticalFK.P1844
import CriticalFK.P1847
import CriticalFK.P1848
import CriticalFK.P1866
import CriticalFK.P1867

/-! The parts of the blocks of a pair of surfaces are read from both inputs by one map: all seven pieces of `P1823Plan` put in. -/
namespace CriticalFK.P1823

theorem Gap5_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hT : CriticalFK.S02.T1_1)
    (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1621.Gap5 :=
  Gap5_plan hC (P1842.Gap1_of hC h9) (P1843.Gap2_of h1 h3 hT hC h9) (P1844.Gap3_of h1 h3) (P1866.Gap4_of h1 h3)
    (P1867.Gap5_of h1 h3) (P1847.Gap6_of h1 h3) (P1848.Gap7_of h1 h3)

end CriticalFK.P1823
#print axioms CriticalFK.P1823.Gap5_of

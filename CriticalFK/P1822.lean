import CriticalFK.P1822Plan
import CriticalFK.P1852

/-! P1822: `P1621.Gap4`. The last piece, the side of a positive node, is `P1852.Gap4_of`. -/
namespace CriticalFK.P1822

/-- **The places of the callers below the entries of a block, in the chart `marks`, are read alike for two surfaces.** -/
theorem Gap4_of (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) (h1 : CriticalFK.S02.T1_1)
    (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1621.Gap4 :=
  Gap4_plan k1 k2 hC h9 (P1852.Gap4_of k1 k2 h1 h9)

end CriticalFK.P1822
#print axioms CriticalFK.P1822.Gap4_of

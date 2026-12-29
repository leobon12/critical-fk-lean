import CriticalFK.P1830Plan
import CriticalFK.P1834
import CriticalFK.P1835
import CriticalFK.P1836
import CriticalFK.P1837
import CriticalFK.P1838
import CriticalFK.P1839
import CriticalFK.P1840
import CriticalFK.P1841
import CriticalFK.P1869Plan
import CriticalFK.P1887
import CriticalFK.P1888
import CriticalFK.P1889
import CriticalFK.P1890

/-! The sampler of the marked link (`P1831.Gap5'`): all nine pieces of `P1830Plan` put in. `P1832.Gap0` is the clause on the exploration. -/
namespace CriticalFK.P1830

theorem Gap5'_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (t1 : CriticalFK.S48.TreeExists)
    (t2 : CriticalFK.S48.FanTheorem) (a53 : CriticalFK.S07.P5_3) (b53 : CriticalFK.S44.P5_3) (a57 : CriticalFK.S07.P5_7_repaired)
    (b57 : CriticalFK.S44.P5_7) (hm : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense) (hk : CriticalFK.S44.Q17_clock)
    (h61 : CriticalFK.S10.P6_1) (hdisk : CriticalFK.S10.U6_1c_disk) (hrem : CriticalFK.S10.U6_1c_removal) (hs : CriticalFK.S43.U6_1a)
    (hsg : CriticalFK.S43.U6_1a_signs) (h0 : CriticalFK.P1832.Gap0) : CriticalFK.P1831.Gap5' :=
  Gap5_plan hC h9 P1834.Gap1_of P1835.Gap2_of (P1836.Gap3_of hC h9) P1837.Gap4_of (P1838.Gap5_of hC h9) (P1839.Gap6_of hC h9)
    P1840.Gap7_of P1841.Gap8_of
    (P1869.Gap9_plan hC h9 h0 (P1887.Gap1_of t1 t2 b53 b57 hm hd hk) (P1888.Gap2_of t1 t2 a53 b53 a57 hm hd hk)
      (P1889.Gap3_of hC h9 h61 hdisk hrem hs hsg) (P1890.Gap4_of hC h9))

end CriticalFK.P1830
#print axioms CriticalFK.P1830.Gap5'_of

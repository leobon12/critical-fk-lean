import CriticalFK.P1621Plan
import CriticalFK.P1819
import CriticalFK.P1820
import CriticalFK.P1821
import CriticalFK.P1822
import CriticalFK.P1823Close
import CriticalFK.P1824
import CriticalFK.K14Pieces

/-! One reader for a pair of surfaces: all seven pieces of `P1621Plan` put in (Gap7: `K14Pieces`). -/
namespace CriticalFK.P1621

theorem PairReaders_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hT : CriticalFK.S02.T1_1)
    (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1621.PairReaders :=
  PairReaders_plan hC (P1819.Gap1_of h1 h3) (P1820.Gap2_of h1 h3) (P1821.Gap3_of h1 h3) (P1822.Gap4_of h1 h3 hT hC h9)
    (P1823.Gap5_of h1 h3 hT hC h9) (P1824.Gap6_of h1 h3 hT hC h9)
    (K14.P1621Gap7 h1 h3 hT hC h9)

end CriticalFK.P1621
#print axioms CriticalFK.P1621.PairReaders_of

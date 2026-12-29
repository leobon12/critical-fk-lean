import CriticalFK.P1335Closed
import CriticalFK.P1158Final
import CriticalFK.P1629Relations
import CriticalFK.P1629Compiler
import CriticalFK.P1794
import CriticalFK.P1795
import CriticalFK.P1796

/-! P1540: `P867.Gap3`, the slice discrepancies of a stable chart satisfy no integer relation along an extraction, at random and at
exact size: put together from the finished pieces 11, 12, 13 of the chart compiler (P1794, P1795, P1796) and `P1629.spread_gap3`. -/
namespace CriticalFK.P1540

theorem spreadFree (hE : CriticalFK.I01.PrimaryExtractionExists) (hM : CriticalFK.I01.MosaicLimitsExist) :
    CriticalFK.P1629.SpreadFree :=
  P1794.Gap11_of hE hM P1777.Gap1_of P1778.Gap2_of P1779.Gap3_of P1780.Gap4_of P1781.Gap5_of P1782.Gap6_of P1335.Central_of

theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem) (hE : CriticalFK.I01.PrimaryExtractionExists)
    (hM : CriticalFK.I01.MosaicLimitsExist) : CriticalFK.P867.Gap3 :=
  P1629.spread_gap3 (P1629.ringSpread_of (spreadFree hE hM)
    (P1796.Gap13_of h1 h2 P1612.Gap1_of P1613.Gap2_of P1614.Gap3_of P1615.Gap4_of P1616.Gap5_of P1617.Gap6_of P1618.Gap7_of
      P1795.Gap12_of (spreadFree hE hM)))

end CriticalFK.P1540
#print axioms CriticalFK.P1540.Gap3_of

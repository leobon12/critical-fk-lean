import CriticalFK.P1617
import CriticalFK.P1618
import CriticalFK.P1629
import CriticalFK.P1629Plan
import CriticalFK.P1777
import CriticalFK.P1778
import CriticalFK.P1779
import CriticalFK.P1780
import CriticalFK.P1781
import CriticalFK.P1782
import CriticalFK.P1792
import CriticalFK.P1793
import CriticalFK.P1794
import CriticalFK.P1795
import CriticalFK.P1796
import CriticalFK.P1797
import CriticalFK.P1798
import CriticalFK.P1799
import CriticalFK.P1800
import CriticalFK.P1801Final
import CriticalFK.P1802
import CriticalFK.P1803
import CriticalFK.P1804
import CriticalFK.P1805

/-! The plan P1629 with all its pieces put in. -/

theorem CriticalFK.P1629.FiniteChartCompilation_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem)
    (h3 : CriticalFK.I01.PrimaryExtractionExists)
    (h4 : CriticalFK.I01.MosaicLimitsExist) :
    CriticalFK.I01.FiniteChartCompilation :=
  (@CriticalFK.P1629.Compiler_plan h1 h2 CriticalFK.P1792.Gap1_of CriticalFK.P1798.Gap2_of CriticalFK.P1799.Gap3_of (@CriticalFK.P1800.Gap4_of h1 h2) (@CriticalFK.P1801.Gap5_of h1 h2) (@CriticalFK.P1802.Gap6_of h1 h2) CriticalFK.P1803.Gap7_of CriticalFK.P1804.Gap8_of CriticalFK.P1805.Gap9_of CriticalFK.P1793.Gap10_of (@CriticalFK.P1794.Gap11_of h3 h4) CriticalFK.P1795.Gap12_of (@CriticalFK.P1796.Gap13_of h1 h2) (@CriticalFK.P1797.Gap14_of h1 h2) CriticalFK.P1777.Gap1_of CriticalFK.P1778.Gap2_of CriticalFK.P1779.Gap3_of CriticalFK.P1780.Gap4_of CriticalFK.P1781.Gap5_of CriticalFK.P1782.Gap6_of CriticalFK.P1617.Gap6_of CriticalFK.P1618.Gap7_of)

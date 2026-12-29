import CriticalFK.P1192Plan
import CriticalFK.P2120Fair
import CriticalFK.P2121
import CriticalFK.P2122
import CriticalFK.P2123
import CriticalFK.P2124
import CriticalFK.P2126Final

/-! The plan P1192 with all its pieces put in. -/

theorem CriticalFK.P1192.Gap4_of
    (h1 : CriticalFK.I01.BlockReadoutBorel)
    (h2 : CriticalFK.I01.ChartCutBorel)
    (h3 : CriticalFK.I01.ChartMarkingFinite)
    (h4 : CriticalFK.S48.TreeExists)
    (h5 : CriticalFK.S48.FanTheorem)
    (h6 : CriticalFK.I01.L7_16_actual)
    (h7 : CriticalFK.I01.CompletionLimitExists) :
    CriticalFK.P564.Gap4 :=
  (@CriticalFK.P1192.Gap4_plan h1 h2 h3 CriticalFK.P2120.Gap1_of (@CriticalFK.P2121.Gap3_of h4 h5 h6 h7) (@CriticalFK.P2122.Gap4_of h4 h5) (@CriticalFK.P2123.Gap5_of h4 h5) (@CriticalFK.P2124.Gap6_of h4 h5) (@CriticalFK.P2124.Gap7_of h4 h5) (@CriticalFK.P2126.Gap8_of h4 h5 h6 h7))

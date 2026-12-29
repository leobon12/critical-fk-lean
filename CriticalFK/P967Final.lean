import CriticalFK.P1661Gap1
import CriticalFK.P1662
import CriticalFK.P1663Final
import CriticalFK.P1664Final
import CriticalFK.P1665
import CriticalFK.P1666
import CriticalFK.P967Plan

/-! The plan P967 with all its pieces put in. -/

theorem CriticalFK.P967.Gap6_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem) :
    CriticalFK.P551.Gap6 :=
  (@CriticalFK.P967.Gap6_plan CriticalFK.P1661.Gap1_of CriticalFK.P1662.Gap2_of CriticalFK.P1663.Gap3_of CriticalFK.P1664.Gap4_of (@CriticalFK.P1665.Gap5_of h1 h2) (@CriticalFK.P1666.Gap6_of h1 h2))

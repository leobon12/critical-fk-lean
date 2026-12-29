import CriticalFK.P1637Plan
import CriticalFK.P1698Final
import CriticalFK.P1699
import CriticalFK.P1700Final
import CriticalFK.P1701
import CriticalFK.P1702Final
import CriticalFK.P1703
import CriticalFK.P1704Main

/-! The plan P1637 with all its pieces put in. -/

theorem CriticalFK.P1637.Gap1_of
    (h1 : CriticalFK.I01.FiniteFanRealization)
    (h2 : CriticalFK.S48.FanMesh)
    (h3 : CriticalFK.S48.TreeExists)
    (h4 : CriticalFK.S48.FanExists)
    (h5 : CriticalFK.S48.FanTheorem)
    (h6 : CriticalFK.I01.MosaicLimitsExist)
    (h7 : CriticalFK.S08.P5_9)
    (h8 : CriticalFK.S48.LengthAgreement)
    (h9 : CriticalFK.S02.CLE4SphereLaw) (hR : CriticalFK.H18.RealizedExists) :
    CriticalFK.P1599.Gap1 :=
  (@CriticalFK.P1637.Gap1_plan h1 h2 h3 h4 h5 h6 (@CriticalFK.P1698.Gap1_of h2) (@CriticalFK.P1699.Gap2_of h7 h8 h9) (@CriticalFK.P1700.Gap3_of h2) (@CriticalFK.P1701.Gap4_of h2) (@CriticalFK.P1702.Gap5_of h2) (@CriticalFK.P1703.Gap6_of h7) (@CriticalFK.P1704.Gap7_of h6) hR)

import CriticalFK.P1062Clock
import CriticalFK.P658Plan
import CriticalFK.P907
import CriticalFK.P908
import CriticalFK.P909Final
import CriticalFK.P910
import CriticalFK.P911
import CriticalFK.P912
import CriticalFK.P913
import CriticalFK.P914

/-! The plan P658 with all its pieces put in. -/

theorem CriticalFK.P658.FanStep_of
    (h1 : CriticalFK.S48.FanBranch)
    (h2 : CriticalFK.S48.FanExists)
    (h3 : CriticalFK.S48.FanJumpSizes)
    (h4 : CriticalFK.S48.CallerExplores)
    (h5 : CriticalFK.S48.RootsFree)
    (h6 : CriticalFK.S48.UniformStart)
    (h7 : CriticalFK.S48.FiniteFresh)
    (h8 : CriticalFK.S48.TailSmall)
    (h9 : CriticalFK.S03.U3_ringConcentration)
    (h10 : CriticalFK.S48.StepConsistency)
    (h11 : CriticalFK.S48.StepArea)
    (h12 : CriticalFK.S48.LevelMap)
    (h13 : CriticalFK.S48.LevelLifts)
    (h14 : CriticalFK.S48.NearHomeomorphism)
    (h15 : CriticalFK.S48.LevelNear)
    (h16 : CriticalFK.S48.FanMeasurable) :
    CriticalFK.S48.FanStep :=
  (@CriticalFK.P658.FanStep_plan CriticalFK.P907.Gap1_of CriticalFK.P908.Gap2_of CriticalFK.P909.Gap3_of CriticalFK.P910.Gap4_of CriticalFK.P911.Gap5_of CriticalFK.P912.Gap6_of CriticalFK.P1062.Gap9_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16)

theorem CriticalFK.P658.FanTheorem_of
    (h1 : CriticalFK.S48.FanStart)
    (h2 : CriticalFK.S48.FanStep)
    (h3 : CriticalFK.S48.FanMesh)
    (h4 : CriticalFK.S48.FanMeasurable)
    (h5 : CriticalFK.S09.WeakAreaTransfer) :
    CriticalFK.S48.FanTheorem :=
  (@CriticalFK.P658.FanTheorem_plan CriticalFK.P913.Gap7_of CriticalFK.P914.Gap8_of h1 h2 h3 h4 h5)

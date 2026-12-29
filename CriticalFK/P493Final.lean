import CriticalFK.P493NearOff
import CriticalFK.P493Plan
import CriticalFK.P711
import CriticalFK.P712
import CriticalFK.P713
import CriticalFK.P714
import CriticalFK.P715
import CriticalFK.P716
import CriticalFK.P717Main
import CriticalFK.P718

/-! The plan P493 with all its pieces put in. -/

theorem CriticalFK.P493.ReservoirTheorem_of
    (h1 : CriticalFK.S48.StepOpen)
    (h2 : CriticalFK.S48.DiskTheorem)
    (h3 : CriticalFK.S48.CapSphere)
    (h4 : CriticalFK.S48.UnpinchedFrame)
    (h5 : CriticalFK.S48.LevelMap)
    (h6 : CriticalFK.S48.LevelLifts)
    (h7 : CriticalFK.S48.NearHomeomorphism)
    (h8 : CriticalFK.S48.LevelNear)
    (h9 : CriticalFK.S48.StepConsistency)
    (h10 : CriticalFK.S09.L5_12_fresh)
    (h11 : CriticalFK.S09.WeakAreaTransfer)
    (h12 : CriticalFK.S48.StepArea)
    (h13 : CriticalFK.S07.L5_1) :
    CriticalFK.S48.ReservoirTheorem :=
  (@CriticalFK.P493.ReservoirTheorem_plan CriticalFK.P711.Gap1_of CriticalFK.P712.Gap2_of CriticalFK.P713.Gap3_of CriticalFK.P714.Gap4_of CriticalFK.P715.Gap5_of CriticalFK.P716.Gap6_of CriticalFK.P717.Gap7_of CriticalFK.P718.Gap8_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)

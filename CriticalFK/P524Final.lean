import CriticalFK.P1421Final
import CriticalFK.P1422Final
import CriticalFK.P1423Final
import CriticalFK.P1424
import CriticalFK.P1425
import CriticalFK.P524Growth
import CriticalFK.P524Plan

/-! The plan P524 with all its pieces put in. -/

theorem CriticalFK.P524.U9_6b_of
    (h1 : CriticalFK.I01.L9_8)
    (h2 : CriticalFK.I01.OrdinaryExtractionExists)
    (h3 : CriticalFK.I01.OrdinaryShortcutInput) :
    CriticalFK.I01.U9_6b :=
  (@CriticalFK.P524.U9_6b_plan (@CriticalFK.P1421.Gap1_of h1 h2 h3) (@CriticalFK.P1422.Gap2_of h1 h2 h3))

theorem CriticalFK.P524.U9_6c_of
    (h1 : CriticalFK.I01.OrdinaryShortcutInput)
    (h2 : CriticalFK.I01.WindingQuantiles)
    (h3 : CriticalFK.I01.QuantileLevelChange)
    (h4 : CriticalFK.I01.L9_8)
    (h5 : CriticalFK.I01.OrdinaryExtractionExists)
    (h6 : CriticalFK.I01.U9_6b) :
    CriticalFK.I01.U9_6c :=
  (@CriticalFK.P524.U9_6c_plan (@CriticalFK.P1423.Gap3_of h1 h2 h3) (@CriticalFK.P1424.Gap4_of h4) (@CriticalFK.P1425.Gap5_of h5 h1) h6 h5)

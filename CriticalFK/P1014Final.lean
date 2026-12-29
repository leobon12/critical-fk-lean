import CriticalFK.P1014Plan
import CriticalFK.P1080Final
import CriticalFK.P1081Star
import CriticalFK.P1082Final

/-! The plan P1014 with all its pieces put in. -/

theorem CriticalFK.P1014.Gap12_of
    (h1 : CriticalFK.S02.CLE4SphereLaw) :
    CriticalFK.P801.Gap12 :=
  (@CriticalFK.P1014.Gap12_plan (@CriticalFK.P1080.Gap1_of h1) (@CriticalFK.P1081.Gap2_of h1) CriticalFK.P1082.Gap3_of)

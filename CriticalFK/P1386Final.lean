import CriticalFK.P1386Plan
import CriticalFK.P1386Shared
import CriticalFK.P1513
import CriticalFK.P1514
import CriticalFK.P1631Final

/-! The plan P1386 with all its pieces put in. -/

theorem CriticalFK.P1386.Gap5_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem)
    (h3 : CriticalFK.I01.SurfaceFamilyExists)
    (h4 : CriticalFK.I01.L7_27_actual)
    (h5 : CriticalFK.I01.C8_4b)
    (h6 : CriticalFK.I01.L8_2_similarity_actual)
    (h7 : CriticalFK.I01.FieldCompanionExtension) :
    CriticalFK.P703.Gap5 :=
  (@CriticalFK.P1386.Gap5_plan (@CriticalFK.P1386.Gap1_of_shared (@CriticalFK.P1631.Gap1_of h1 h2)) (@CriticalFK.P1386.Gap2_of_shared (@CriticalFK.P1513.Gap1_of h1 h2)) (@CriticalFK.P1386.Gap3_of_shared (@CriticalFK.P1514.Gap2_of h1 h2)) h3 h4 h5 h6 h7)

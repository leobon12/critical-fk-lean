import CriticalFK.P1942Plan
import CriticalFK.P1963
import CriticalFK.P1964
import CriticalFK.P1965
import CriticalFK.P1966
import CriticalFK.P1967Final
import CriticalFK.P1968
import CriticalFK.P1969
import CriticalFK.P1970

/-! The plan P1942 with all its pieces put in. -/

theorem CriticalFK.P1942.Gap3_of
    (h1 : CriticalFK.S08.P5_9)
    (h2 : CriticalFK.S02.CLE4SphereLaw)
    (h3 : CriticalFK.S43.U6_1a_signs)
    (h4 : CriticalFK.S10.P6_1)
    (h5 : CriticalFK.S48.LengthAgreement)
    (h6 : CriticalFK.S10.U6_1h) :
    CriticalFK.P1854.Gap3 :=
  (@CriticalFK.P1942.Gap3_plan h1 h2 (@CriticalFK.P1963.Gap1_of h3 h2 h1 h4 h5) (@CriticalFK.P1964.Gap2_of h2 h3 h4) (@CriticalFK.P1965.Gap3_of h1 h5 h2) (@CriticalFK.P1966.Gap4_of h1 h2 h4) CriticalFK.P1967.Gap5_of (@CriticalFK.P1968.Gap6_of h6) CriticalFK.P1969.Gap7_of CriticalFK.P1970.Gap8_of)

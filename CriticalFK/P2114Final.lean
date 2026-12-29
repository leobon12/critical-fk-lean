import CriticalFK.P2114Plan
import CriticalFK.P2184
import CriticalFK.P2185Final
import CriticalFK.P2186
import CriticalFK.P2187
import CriticalFK.P2188Close
import CriticalFK.P2189
import CriticalFK.P2190
import CriticalFK.P2191

/-! The plan P2114 with all its pieces put in. -/

theorem CriticalFK.P2114.Gap5_of
    (h1 : CriticalFK.I01.FieldInputMeasurable)
    (h2 : CriticalFK.S48.TreeExists)
    (h3 : CriticalFK.S48.FanTheorem)
    (h4 : CriticalFK.S02.T1_1)
    (h5 : CriticalFK.S08.P5_9)
    (h6 : CriticalFK.S02.CLE4SphereLaw)
    (h7 : CriticalFK.S10.P6_1)
    (h8 : CriticalFK.S43.U6_1a_signs)
    (h9 : CriticalFK.S07.P5_3)
    (h10 : CriticalFK.S44.P5_3)
    (h11 : CriticalFK.S07.P5_7_repaired)
    (h12 : CriticalFK.S44.P5_3_mixed)
    (h13 : CriticalFK.S44.Q13_dense)
    (h14 : CriticalFK.S44.Q17_clock) :
    CriticalFK.P2069.Gap5 :=
  (@CriticalFK.P2114.Gap5_plan h1 h2 h3 h4 h5 (@CriticalFK.P2184.Gap1_of h4 h6 h5 h7 h8 h2 h3 h9 h10 h11 h12 h13 h14) (@CriticalFK.P2185.Gap2_of h2 h3) (@CriticalFK.P2186.Gap3_of h2 h3) (@CriticalFK.P2187.Gap4_of h2 h3) (@CriticalFK.P2188.Gap5_of h2 h3 h4 h5) (@CriticalFK.P2189.Gap6_of h2 h3) CriticalFK.P2190.Gap7_of CriticalFK.P2191.Gap8_of)

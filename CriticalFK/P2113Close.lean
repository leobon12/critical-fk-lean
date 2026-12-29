import CriticalFK.I01StatementsActualFields
import CriticalFK.S48StatementsStep
import CriticalFK.S48StatementsFan
import CriticalFK.S02StatementsFinal
import CriticalFK.S08StatementsPalm
import CriticalFK.S10StatementsWalls
import CriticalFK.S10StatementsField
import CriticalFK.S07StatementsComplete
import CriticalFK.S44StatementsTexts
import CriticalFK.S07RepairP156
import CriticalFK.S44StatementsMap
import CriticalFK.S44StatementsContacts
import CriticalFK.P2184
import CriticalFK.P2185Final
import CriticalFK.P2186
import CriticalFK.P2187
import CriticalFK.P2189
import CriticalFK.P2190
import CriticalFK.P2191
import CriticalFK.P2113Plan

/-! P2113: closing of P2069.Gap4. Open pieces left: . -/
open CriticalFK in
theorem CriticalFK.P2113.Gap4_closed
    (s1 : CriticalFK.I01.FieldInputMeasurable) (s2 : CriticalFK.S02.CLE4SphereLaw) (s3 : CriticalFK.S02.T1_1) (s4 : CriticalFK.S07.P5_3_complete)
    (s5 : CriticalFK.S07.P5_7_repaired) (s6 : CriticalFK.S08.P5_9) (s7 : CriticalFK.S10.P6_1) (s8 : CriticalFK.S10.U6_1a_signs)
    (s9 : CriticalFK.S44.P5_3) (s10 : CriticalFK.S44.P5_3_mixed) (s11 : CriticalFK.S44.Q13_dense) (s12 : CriticalFK.S44.Q17_clock)
    (s13 : CriticalFK.S48.FanTheorem) (s14 : CriticalFK.S48.TreeExists) :
    CriticalFK.P2069.Gap4 := by
  have a1 : CriticalFK.P2114.Gap1 := CriticalFK.P2184.Gap1_of s3 s2 s6 s7 s8 s14 s13 s4 s9 s5 s10 s11 s12
  have a2 : CriticalFK.P2114.Gap2 := CriticalFK.P2185.Gap2_of s14 s13
  have a3 : CriticalFK.P2114.Gap3 := CriticalFK.P2186.Gap3_of s14 s13
  have a4 : CriticalFK.P2114.Gap4 := CriticalFK.P2187.Gap4_of s14 s13
  have a5 : CriticalFK.P2114.Gap6 := CriticalFK.P2189.Gap6_of s14 s13
  have a6 : CriticalFK.P2114.Gap7 := CriticalFK.P2190.Gap7_of
  have a7 : CriticalFK.P2114.Gap8 := CriticalFK.P2191.Gap8_of
  exact CriticalFK.P2113.Gap4_plan s1 s14 s13 s3 s6 a1 a2 a3 a4 a5 a6 a7

#print axioms CriticalFK.P2113.Gap4_closed

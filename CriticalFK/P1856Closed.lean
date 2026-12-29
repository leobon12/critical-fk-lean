import CriticalFK.S48StatementsStep
import CriticalFK.S48StatementsFan
import CriticalFK.S02StatementsFinal
import CriticalFK.S08StatementsPalm
import CriticalFK.P2044
import CriticalFK.P2046Final
import CriticalFK.P2047
import CriticalFK.P2048
import CriticalFK.S07StatementsComplete
import CriticalFK.S44StatementsTexts
import CriticalFK.S07RepairP156
import CriticalFK.S44StatementsMap
import CriticalFK.S44StatementsContacts
import CriticalFK.P2049
import CriticalFK.P2130
import CriticalFK.P2051Final
import CriticalFK.P1856Plan
import CriticalFK.P2053
import CriticalFK.P2045
import CriticalFK.P2243Defs
import CriticalFK.P2243Final
import CriticalFK.P2052Final
import CriticalFK.P2267

/-! P1856: closing of P1856.MovingReadout. Open pieces left: none. -/
open CriticalFK in
theorem CriticalFK.P1856.MovingReadout_of
    (s1 : CriticalFK.S02.CLE4SphereLaw) (s2 : CriticalFK.S02.T1_1) (s3 : CriticalFK.S07.P5_3_complete) (s4 : CriticalFK.S07.P5_7_repaired)
    (s5 : CriticalFK.S08.P5_9) (s6 : CriticalFK.S44.P5_3) (s7 : CriticalFK.S44.P5_3_mixed) (s8 : CriticalFK.S44.Q13_dense)
    (s9 : CriticalFK.S44.Q17_clock) (s10 : CriticalFK.S48.FanTheorem) (s11 : CriticalFK.S48.TreeExists) :
    CriticalFK.P1856.MovingReadout := by
  have a1 : CriticalFK.P1856.Gap1 := CriticalFK.P2044.Gap1_of
  have a2 : CriticalFK.P1856.Gap2 := CriticalFK.P2046.Gap2_of
  have a3 : CriticalFK.P1856.Gap3 := CriticalFK.P2047.Gap3_of
  have a4 : CriticalFK.P1856.Gap4 := CriticalFK.P2048.Gap4_of
  have a5 : CriticalFK.P1856.Gap5 := CriticalFK.P2049.Gap5_of s3 s6 s4 s7 s8 s9 s11 s10
  have a6 : CriticalFK.P1856.Gap6 := CriticalFK.P2130.Gap6_of
  have a7 : CriticalFK.P1856.Gap7 := CriticalFK.P2051.Gap7_of
  have a8 : CriticalFK.P1856.Gap9 := CriticalFK.P2053.Gap9_of
  have a9 : CriticalFK.P1856.Gap10 := CriticalFK.P2045.Gap10_of
  exact CriticalFK.P2243.moving_plan s11 s10 s2 s1 s5 a1 a2 a3 a4 a5 a6 a7 CriticalFK.P2052.Gap8R_of a8 a9 CriticalFK.P2243.Heads_of CriticalFK.P2267.Gap5_of

#print axioms CriticalFK.P1856.MovingReadout_of

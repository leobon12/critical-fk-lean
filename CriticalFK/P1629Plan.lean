import CriticalFK.P1629Compiler
import CriticalFK.P1335Plan
import CriticalFK.P1734Close

/-! The plan of `P1629Compiler.lean` with everything put in that is proved: `P1682.Gap2`, `P1335.CentralFact` and `P1158.Gap1` to `Gap5`. Left are the fourteen
pieces `P1629.Gap1` to `Gap14` (texts and comments in `P1629Compiler.lean`), `P1335.Gap1` to `Gap6` and `P1158.Gap6`, `Gap7`. -/
theorem CriticalFK.P1629.Compiler_plan (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem)
    (h1 : CriticalFK.P1629.Gap1) (h2 : CriticalFK.P1629.Gap2) (h3 : CriticalFK.P1629.Gap3) (h4 : CriticalFK.P1629.Gap4) (h5 : CriticalFK.P1629.Gap5)
    (h6 : CriticalFK.P1629.Gap6) (h7 : CriticalFK.P1629.Gap7) (h8 : CriticalFK.P1629.Gap8) (h9 : CriticalFK.P1629.Gap9) (h10 : CriticalFK.P1629.Gap10)
    (h11 : CriticalFK.P1629.Gap11) (h12 : CriticalFK.P1629.Gap12) (h13 : CriticalFK.P1629.Gap13) (h14 : CriticalFK.P1629.Gap14)
    (r1 : CriticalFK.P1335.Gap1) (r2 : CriticalFK.P1335.Gap2) (r3 : CriticalFK.P1335.Gap3) (r4 : CriticalFK.P1335.Gap4) (r5 : CriticalFK.P1335.Gap5)
    (r6 : CriticalFK.P1335.Gap6) (q6 : CriticalFK.P1158.Gap6) (q7 : CriticalFK.P1158.Gap7) : CriticalFK.I01.FiniteChartCompilation :=
  CriticalFK.P1629.FiniteChartCompilation_plan hT hF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 CriticalFK.P1734.twoSides_closed r1 r2 r3 r4 r5 r6
    CriticalFK.P1335.Central_of CriticalFK.P1612.Gap1_of CriticalFK.P1613.Gap2_of CriticalFK.P1614.Gap3_of CriticalFK.P1615.Gap4_of CriticalFK.P1616.Gap5_of q6 q7
#print axioms CriticalFK.P1629.Compiler_plan

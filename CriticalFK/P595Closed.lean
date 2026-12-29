import CriticalFK.P1856Closed
import CriticalFK.K16Bridges
import CriticalFK.P701Plan

/-! P595: closing of `I01.L7_20_readout_actual` (Lemma 7.20 for actual surfaces) and of `P701.Gap9`. Open pieces left: none. -/

theorem CriticalFK.P595.L7_20_readout_closed
    (s1 : CriticalFK.S02.CLE4SphereLaw) (s2 : CriticalFK.S02.T1_1) (s3 : CriticalFK.S07.P5_3_complete) (s4 : CriticalFK.S07.P5_7_repaired)
    (s5 : CriticalFK.S08.P5_9) (s6 : CriticalFK.S44.P5_3) (s7 : CriticalFK.S44.P5_3_mixed) (s8 : CriticalFK.S44.Q13_dense)
    (s9 : CriticalFK.S44.Q17_clock) (s10 : CriticalFK.S48.FanTheorem) (s11 : CriticalFK.S48.TreeExists) :
    CriticalFK.I01.L7_20_readout_actual :=
  CriticalFK.K16.L7_20_readout_of (CriticalFK.P1856.MovingReadout_of s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)

theorem CriticalFK.P595.Gap9_closed
    (s1 : CriticalFK.S02.CLE4SphereLaw) (s2 : CriticalFK.S02.T1_1) (s3 : CriticalFK.S07.P5_3_complete) (s4 : CriticalFK.S07.P5_7_repaired)
    (s5 : CriticalFK.S08.P5_9) (s6 : CriticalFK.S44.P5_3) (s7 : CriticalFK.S44.P5_3_mixed) (s8 : CriticalFK.S44.Q13_dense)
    (s9 : CriticalFK.S44.Q17_clock) (s10 : CriticalFK.S48.FanTheorem) (s11 : CriticalFK.S48.TreeExists) :
    CriticalFK.P701.Gap9 :=
  CriticalFK.K16.moving_iff.1 (CriticalFK.P1856.MovingReadout_of s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)

#print axioms CriticalFK.P595.L7_20_readout_closed
#print axioms CriticalFK.P595.Gap9_closed

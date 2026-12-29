import CriticalFK.P2000Use
import CriticalFK.P2001
import CriticalFK.P2002
import CriticalFK.P2003
import CriticalFK.P2004

/-! P2000: the plan P1948 with all finished pieces: P2000 (piece 2, repaired), P2001, P2002, P2003, P2004. Only `P1948.Gap1` is left. -/
namespace CriticalFK.P2000

/-- **The readout from the piece 1 and named earlier statements.** -/
theorem Readout_last (g1 : CriticalFK.P1948.Gap1) (t1 : CriticalFK.S48.TreeExists) (t2 : CriticalFK.S48.FanTheorem) (t3 : CriticalFK.S02.T1_1)
    (t4 : CriticalFK.S08.P5_9) (hC : CriticalFK.I01.ChartsFromInput) : CriticalFK.P1948.Readout :=
  Use.Readout_of g1 (CriticalFK.P2001.Gap3_of t1 t2 t3 t4) (CriticalFK.P2002.Gap4_of t1 t2) CriticalFK.P2003.Gap5_of
    CriticalFK.P2004.Gap6_of t1 t2 t3 t4 hC

end CriticalFK.P2000
#print axioms CriticalFK.P2000.Readout_last

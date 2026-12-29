import CriticalFK.P1784
import CriticalFK.P1617
import CriticalFK.P1618
import CriticalFK.P1619

/-! `P887.Gap7` with the last piece put in. -/

theorem CriticalFK.P1784.Gap7_closed (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem)
    (hfam : CriticalFK.I01.SurfaceFamilyExists) (hblk : CriticalFK.I01.SurfaceBlockExtractionExists) : CriticalFK.P887.Gap7 :=
  CriticalFK.P1784.Gap7_of t f hfam hblk
    (CriticalFK.P1784.freshHole_of CriticalFK.P1617.Gap6_of CriticalFK.P1618.Gap7_of CriticalFK.P1619.Gap8_of)
#print axioms CriticalFK.P1784.Gap7_closed

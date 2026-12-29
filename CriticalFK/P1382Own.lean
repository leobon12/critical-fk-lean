import CriticalFK.P1382Shared
import CriticalFK.P1513
import CriticalFK.P1514
import CriticalFK.P1650
import CriticalFK.P1651
import CriticalFK.P1652
import CriticalFK.P1653
import CriticalFK.P1654
import CriticalFK.P1655
import CriticalFK.P1656

/-! P1382: both forms of the recoupling, all eight pieces put in. -/
theorem CriticalFK.P1382.Gap1_final (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem) : CriticalFK.P1382.Gap1 :=
  CriticalFK.P1382.Gap1_of_shared (CriticalFK.P1513.Gap1_of t f) (CriticalFK.P1514.Gap2_of t f)

theorem CriticalFK.P1382.RawDecoratedRecoupling_of (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem) :
    CriticalFK.I01.RawDecoratedRecoupling :=
  CriticalFK.P1382.FreeRecoupling_plan (CriticalFK.P1382.Gap1_final t f) CriticalFK.P1650.Gap2_of CriticalFK.P1651.Gap3_of
    CriticalFK.P1652.Gap4_of CriticalFK.P1653.Gap5_of CriticalFK.P1654.Gap6_of CriticalFK.P1655.Gap7_of CriticalFK.P1656.Gap8_of

theorem CriticalFK.P1382.UnitRecoupling_of (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem) : CriticalFK.P703.Gap1 :=
  CriticalFK.P1382.UnitRecoupling_plan (CriticalFK.P1382.Gap1_final t f) CriticalFK.P1650.Gap2_of CriticalFK.P1651.Gap3_of
    CriticalFK.P1652.Gap4_of CriticalFK.P1653.Gap5_of CriticalFK.P1654.Gap6_of CriticalFK.P1655.Gap7_of CriticalFK.P1656.Gap8_of

#print axioms CriticalFK.P1382.RawDecoratedRecoupling_of
#print axioms CriticalFK.P1382.UnitRecoupling_of

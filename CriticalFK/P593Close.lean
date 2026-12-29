import CriticalFK.P593Top
import CriticalFK.P593Back
import CriticalFK.P593Reach
import CriticalFK.P593Marks
import CriticalFK.P1878
import CriticalFK.P1879
import CriticalFK.P1880
import CriticalFK.P1881
import CriticalFK.P1882

/-! P593: `I01.E7_2_embedded_actual`, the product rule (7.2) for all charts, all extractions and both kinds of surfaces. All steps of this task are
proved; the five pieces of the plan P1825 (`Firmly`, `Clearly`, `Reg`, `NoTies`, `Spread`) are proved too (P1878 to P1882) and used by `P593Lower.finds_exists`
(one Borel map finds the continuations of a block for all extractions) and `P593Back.restorable_of` (the labels can be restored). -/
noncomputable section
namespace CriticalFK.P593
open I01

/-- **The used marks are read from tree and axes.** -/
theorem marksRead (t : S48.TreeExists) (f : S48.FanTheorem) : MarksRead := marksRead_of t f sameMarks_of markReach_of

/-- The goal from the five pieces of P1825 and earlier steps. -/
theorem E7_2_embedded_actual_plan (k1 : CriticalFK.P1825.Gap1) (k2 : CriticalFK.P1825.Gap2) (k3 : CriticalFK.P1825.Gap3)
    (k4 : CriticalFK.P1825.Gap4) (k5 : CriticalFK.P1825.Gap5)
    (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem) (hfam : CriticalFK.I01.SurfaceFamilyExists)
    (hblk : CriticalFK.I01.SurfaceBlockExtractionExists) (hr : CriticalFK.I01.L7_15_readers) (hd : CriticalFK.I01.L7_15_dense_actual)
    (hU : CriticalFK.I01.UnitReaders) (hP : CriticalFK.I01.P7_19_actual) (hC : CriticalFK.I01.ChartsFromInput)
    (hff : CriticalFK.I01.U7_4_factorization_actual) : CriticalFK.I01.E7_2_embedded_actual :=
  E7_2_embedded_core t f hfam hblk hr hU hP hC hff (finds_exists k1 k2 k3 k4 k5 t f hd) (restorable_of k1 k2 k3 k4 k5 t f hd) (marksRead t f)

/-- **The goal.** -/
theorem E7_2_embedded_actual_of (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem) (hfam : CriticalFK.I01.SurfaceFamilyExists)
    (hblk : CriticalFK.I01.SurfaceBlockExtractionExists) (hr : CriticalFK.I01.L7_15_readers) (hd : CriticalFK.I01.L7_15_dense_actual)
    (hU : CriticalFK.I01.UnitReaders) (hP : CriticalFK.I01.P7_19_actual) (hC : CriticalFK.I01.ChartsFromInput)
    (hff : CriticalFK.I01.U7_4_factorization_actual) : CriticalFK.I01.E7_2_embedded_actual :=
  E7_2_embedded_actual_plan P1878.Gap1_of P1879.Gap2_of P1880.Gap3_of P1881.Gap4_of P1882.Gap5_of t f hfam hblk hr hd hU hP hC hff

end CriticalFK.P593
#print axioms CriticalFK.P593.E7_2_embedded_actual_of

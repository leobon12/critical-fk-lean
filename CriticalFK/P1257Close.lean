import CriticalFK.P1257Blue
import CriticalFK.P1742
import CriticalFK.P508Plan

/-! `P508.Gap5`: diameters of the balanced trunks on the sphere, from the argument of P1257 and the finite geometry of P1742. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1257

theorem Gap5_of (h1 : CriticalFK.S09.C5_19) (h2 : CriticalFK.S09.IntrinsicLengthCorrect) (h3 : CriticalFK.S02.T1_1)
    (h4 : CriticalFK.S08.P5_9) (hE : CriticalFK.I01.E9_13_actual) (hU : CriticalFK.I01.U9_6c) : CriticalFK.P508.Gap5 := by
  intro _ hrec _ hP hbad hL _ _
  exact Gap5_of_carries h1 h2 h3 h4 hL hP hE hU hrec hbad CriticalFK.P1742.CarriesAll_of

end CriticalFK.P1257
#print axioms CriticalFK.P1257.Gap5_of

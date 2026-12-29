import CriticalFK.P793Whole
import CriticalFK.P793Field
import CriticalFK.P793Cut
import CriticalFK.P617Plan

/-! P793: `P617.Gap3`, the area of the seam of a sphere cut is 0 and the total area is finite. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P793
open S49

theorem Gap3_of (h1 : CriticalFK.S43.WholePlane) (h2 : CriticalFK.S43.WholePlaneLocalCoupling) :
    CriticalFK.P617.Gap3 := by
  intro _ hU J H
  exact (seam_null H (fun _ hN h0 => twoEnded_null hU hN h0) (whole_null h1 h2)).and
    (field_ae H (p := fun h => mass 2 h < ⊤)
      (measurableSet_lt P602.measurable_mass measurable_const)
      (P602.twoEnded_positiveFinite.mono fun _ h => h.2))

/-- The statement for which the gap was made. -/
theorem E3_area_of (h1 : CriticalFK.S43.WholePlane)
    (h2 : CriticalFK.S43.WholePlaneLocalCoupling) (h3 : CriticalFK.S01.L2_5)
    (h4 : CriticalFK.S01.U2_5_NullSets) : CriticalFK.S49.E3_area :=
  P617.E3_area_plan (Gap3_of h1 h2) h3 h4

#print axioms Gap3_of
#print axioms E3_area_of
end CriticalFK.P793

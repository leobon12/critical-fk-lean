import CriticalFK.P602Plan
import CriticalFK.P11SphereInversion

/-! Inversion of the maximum-zero critical cylinder field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P708
open S49

def baseField (ω : S01.ShapeSample) : CField :=
  S01.chargedCylinder 2 (S01.cylinderShape 0 ω)

def baseLaw : Measure CField := S01.shapeLaw.map baseField

theorem measurable_baseField : Measurable baseField :=
  (P47.measurable_chargedCylinder 2).comp (P47.measurable_cylinderShape 0)

instance : IsProbabilityMeasure baseLaw :=
  (Measure.isProbabilityMeasure_map_iff measurable_baseField.aemeasurable).2 inferInstance

def restrictedLaw : Measure CField :=
  (Anc.maxZeroC 2 0).map (restrictField deletedPlane)

theorem measurable_inverse : Measurable (chg 2 deletedPlane S49.inv : CField → CField) := by
  have he : (fun z : ℂ => 1 / z) = S49.inv := by funext z; simp [S49.inv]
  rw [← he]
  exact measurable_chg 2 S04C1.conf_inv_plane

theorem restrictedLaw_inverse :
    restrictedLaw.map (chg 2 deletedPlane S49.inv) = restrictedLaw := by
  unfold restrictedLaw
  rw [Measure.map_map measurable_inverse (Lib.N2_3R.measurable_restrictField le_top)]
  have he : (fun z : ℂ => 1 / z) = S49.inv := by funext z; simp [S49.inv]
  rw [← he]
  exact (P11.maxZero_inverse_law 2 0).2

theorem baseLaw_eq_restrictedLaw : baseLaw = restrictedLaw := by
  have hp : S01.shapeLaw.map (S01.planeShape 2 0) = Anc.maxZeroC 2 0 := by
    simpa [S01.drift, F12.maximumZeroLaw, F12.radialDrift] using
      F12.shapeLaw_map_planeShape 2
  have hr : (fun ω => restrictField deletedPlane (S01.planeShape 2 0 ω))
      =ᵐ[S01.shapeLaw] baseField := by
    have hq : ST2.QGamma 2 = 2 := by norm_num [ST2.QGamma]
    change ∀ᵐ ω ∂S01.shapeLaw, restrictField deletedPlane (S01.planeShape 2 0 ω) =
      S01.chargedCylinder 2 (S01.cylinderShape 0 ω)
    simpa only [hq] using F12.shape_restriction 2 0
  calc
    baseLaw = S01.shapeLaw.map
        (fun ω => restrictField deletedPlane (S01.planeShape 2 0 ω)) :=
      Measure.map_congr hr.symm
    _ = (S01.shapeLaw.map (S01.planeShape 2 0)).map (restrictField deletedPlane) :=
      (AEMeasurable.map_map_of_aemeasurable
        (Lib.N2_3R.measurable_restrictField le_top).aemeasurable
        (F12.planeShape_aemeasurable 2 0)).symm
    _ = restrictedLaw := by rw [hp]; rfl

end CriticalFK.P708

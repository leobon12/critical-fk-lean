import CriticalFK.P605Defs
import CriticalFK.P47Cylinder
import CriticalFK.P02Normalization

/-! The sphere observation is Borel on its full sample space. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P605
open S49

theorem core_le (K : ℝ) : coreWin K ≤ deletedPlane := by
  intro z hz
  have hz0 : z ≠ 0 := (interior_subset hz).1
  change z ∈ interior (({0} : Set ℂ)ᶜ)
  rw [isOpen_compl_singleton.interior_eq]
  exact hz0

theorem measurable_twoEndedAt : Measurable twoEndedAt :=
  (P47.measurable_chargedCylinder 2).comp
    (P02.measurable_shift.comp
      (((P47.measurable_cylinderShape 0).comp measurable_snd).prodMk measurable_fst))

theorem measurable_centredSphere (K : ℝ) : Measurable (centredSphere K) :=
  measurable_fst.prodMk
    ((Lib.N2_3R.measurable_restrictField (core_le K)).comp measurable_twoEndedAt)

end CriticalFK.P605

import CriticalFK.P54SampleLocal
import CriticalFK.P51Locality

/-! One cylinder event supplies the pathwise near-critical limits. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P54
open S01 MoT.S03S2

theorem charged_criticalCylinder_add (ω : ShapeSample) :
    chargedCylinder 2 (criticalCylinderField ω) =
      chargedCylinder 2 (lateralField ω) + regular deletedPlane
        (fun z => -radialDeficit 0 ω (Real.log ‖z‖) - Real.log (criticalTotal ω).toReal / 2) := by
  have hr := P47.radial_plane_locallyIntegrable 0 ω
  rw [show (fun z : ℂ => -radialDeficit 0 ω (Real.log ‖z‖) -
      Real.log (criticalTotal ω).toReal / 2) =
    (fun z => -radialDeficit 0 ω (Real.log ‖z‖) +
      (-Real.log (criticalTotal ω).toReal / 2)) by funext z; ring,
    reg_add (f := fun z => -radialDeficit 0 ω (Real.log ‖z‖))
      (g := fun _ => -Real.log (criticalTotal ω).toReal / 2) hr.neg
      (loc_cont continuousOn_const),
    reg_neg (g := fun z => radialDeficit 0 ω (Real.log ‖z‖)) hr]
  unfold chargedCylinder criticalCylinderField cylinderShape shift
  abel

theorem criticalCylinder_criticalGood (h22 : S01.L2_2) :
    ∀ᵐ ω ∂shapeLaw, P47.CriticalGood (chargedCylinder 2 (criticalCylinderField ω)) := by
  filter_upwards [lateral_criticalGood h22, P49.radialDeficit_good] with ω hg hr
  rw [charged_criticalCylinder_add]
  exact P47.criticalGood_add hg
    (((hr 0).1.comp_continuousOn continuousOn_lognorm).neg.sub continuousOn_const)

theorem criticalChaos_restrict_nonzero {U V : Window} (hVU : V ≤ U) {h : Fld U}
    (hn : criticalChaos h ≠ 0) :
    criticalChaos (restrictField V h) = (criticalChaos h).restrict (points V) := by
  have H := P53.criticalChaos_limit_of_ne_zero hn
  exact P53.criticalChaos_eq (P51.sequenceLimit_restrict hVU H
    (P51.eventually_qArea_limit_of_nonzero H hn))

theorem criticalChaos_restrict_eq_or_zero {U V : Window} (hVU : V ≤ U) (h : Fld U) :
    criticalChaos h = 0 ∨
      criticalChaos (restrictField V h) = (criticalChaos h).restrict (points V) := by
  by_cases hn : criticalChaos h = 0
  · exact Or.inl hn
  · exact Or.inr (criticalChaos_restrict_nonzero hVU hn)

end CriticalFK.P54

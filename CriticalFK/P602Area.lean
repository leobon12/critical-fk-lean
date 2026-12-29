import CriticalFK.P602Base
import CriticalFK.P94Convergence
import CriticalFK.P47MassProperties
import CriticalFK.P08L24
import CriticalFK.P49Radial

/-! Identification and finiteness of the unnormalized cylinder area. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P602
open S49

theorem baseArea_eq : ∀ᵐ ω ∂S01.shapeLaw,
    S41.area 2 (S01.chargedCylinder 2 (S01.cylinderShape 0 ω)) =
      S01.criticalCylinderMeasure ω := by
  filter_upwards [P47.lateral_criticalGood P94.E2_1_proved,
    P49.radialDeficit_good] with ω hg hr
  have hu : ContinuousOn (fun z : ℂ => -S01.radialDeficit 0 ω (Real.log ‖z‖))
      (points deletedPlane) :=
    ((hr 0).1.comp_continuousOn P47.continuousOn_lognorm).neg
  have he : S01.chargedCylinder 2 (S01.cylinderShape 0 ω) =
      S01.chargedCylinder 2 (S01.lateralField ω) +
        regular deletedPlane (fun z => -S01.radialDeficit 0 ω (Real.log ‖z‖)) := by
    rw [MoT.S03S2.reg_neg (P47.radial_plane_locallyIntegrable 0 ω)]
    unfold S01.chargedCylinder S01.cylinderShape
    abel
  simp only [S41.area, ite_true, he]
  have h := P47.criticalChaos_eq (P47.sequenceLimit_add hg.1 hg.2.2 hu)
  simpa only [S01.criticalCylinderMeasure, S01.lateralCritical, mul_neg,
    neg_mul] using h

theorem total_positiveFinite : ∀ᵐ ω ∂S01.shapeLaw,
    S01.positiveFinite (S01.criticalTotal ω) :=
  P47.critical_positiveFinite P94.E2_1_proved
    (P44.U2_3_Tail_of (P08.L2_4_of P94.E2_1_proved))

theorem baseMass_eq : ∀ᵐ ω ∂S01.shapeLaw,
    mass 2 (S01.chargedCylinder 2 (S01.cylinderShape 0 ω)) = S01.criticalTotal ω :=
  baseArea_eq.mono fun ω h => congrArg (fun μ : Measure ℂ => μ univ) h

theorem twoEnded_positiveFinite : ∀ᵐ h ∂twoEnded, 0 < mass 2 h ∧ mass 2 h < ⊤ := by
  apply (ae_map_iff measurable_twoEndedAt.aemeasurable
    ((measurableSet_lt measurable_const measurable_mass).inter
      (measurableSet_lt measurable_mass measurable_const))).2
  have hbase := (Measure.quasiMeasurePreserving_snd
    (μ := (2 : ℝ≥0∞) • (volume : Measure ℝ)) (ν := S01.shapeLaw)).ae baseMass_eq
  have hpos := (Measure.quasiMeasurePreserving_snd
    (μ := (2 : ℝ≥0∞) • (volume : Measure ℝ)) (ν := S01.shapeLaw)).ae total_positiveFinite
  filter_upwards [hbase, hpos] with p he hp
  change 0 < mass 2 (twoEndedAt p) ∧ mass 2 (twoEndedAt p) < ⊤
  rw [mass_twoEndedAt, he]
  exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hp.1.ne',
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp.2⟩

end CriticalFK.P602

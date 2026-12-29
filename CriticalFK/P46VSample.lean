import CriticalFK.P46VInputs
import CriticalFK.P54SampleLocal
import CriticalFK.P54DerivativeIntegrable
import CriticalFK.P03RegularChart
import CriticalFK.ST2MetricCharts

/-! The compact observation law and its charged-field readout. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P46
open S01 MoT.S03S2

theorem plane_sample_probability (h6 : S01.P2_6) : IsProbabilityMeasure P54.planeSampleLaw := by
  apply (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
  rw [P54.planeSampleLaw_fst h6]
  infer_instance

theorem compact_sample_pinned_ac (h6 : S01.P2_6) (h28 : S01.L2_8)
    (U : Window) (hUc : IsCompact (closure (points U)))
    (hUW : closure (points U) ⊆ points sampledPlaneWindow)
    (hne : (points U).Nonempty) (ρ : Test U) (hρ : (∫ z : ℂ, ρ z) = 1) :
    P54.planeSampleLaw.map (fun p => pin ρ (restrictField U (P54.normalizedSampleField p))) ≪
      pinnedReference U ρ := by
  have hUD : U ≤ deletedPlane :=
    (subset_closure.trans hUW).trans P54.sampledWindow_le_deleted
  have ha := P54.normalized_translated_pinned_ac h28 P54.gaussian_translation_density
    (P54.translatedOneSampleLaw_nonzero h6 compact_chart_local_limits _) hUc hUW ρ hρ hne
  have hm := P40.measurable_pin_restrict hUD ρ
  erw [← Measure.map_map hm P54.measurable_normalizedTranslatedField,
    P54.translated_normalized_law h6 compact_chart_local_limits P54.gaussian_translation_density,
    Measure.map_map hm P54.measurable_normalizedSampleField] at ha
  exact ha

theorem chartAway_regular {U : Window} (hU : ST2.ChartAway (Homeomorph.refl ST2.Sphere) U) :
    closure (points U) ⊆ points sampledPlaneWindow := by
  intro z hz
  exact (P03.pt_mem_punctured_iff_regular z).mp (hU.2 ⟨z, hz, rfl⟩)

theorem cylinder_charge_continuous :
    ContinuousOn (fun z : ℂ => -(2 * Real.log ‖z‖)) (points sampledPlaneWindow) := by
  apply ContinuousOn.neg
  apply continuousOn_const.mul
  exact continuous_norm.continuousOn.log fun z hz =>
    norm_ne_zero_iff.mpr ((P50.mem_deleted z).mp (P54.sampledWindow_le_deleted hz))

theorem compact_sample_field (h6 : S01.P2_6) (U : Window) (hUW : U ≤ sampledPlaneWindow) :
    ∀ᵐ p ∂P54.planeSampleLaw,
      restrictField U (ST2.localField 2 (endMarkedState (p.1, pt p.2)).1) =
        restrictField U (P54.normalizedSampleField p) +
          regular U (fun z => -(2 * Real.log ‖z‖)) := by
  filter_upwards [P54.planeSample_state_field h6 compact_chart_local_limits] with p hp
  have he := congrArg (restrictField U) hp
  rw [rest_rest hUW le_top, P54.charged_restrict, rest_add hUW,
    rest_rest hUW P54.sampledWindow_le_deleted,
    rest_reg hUW (loc_cont cylinder_charge_continuous)] at he
  exact he

end CriticalFK.P46

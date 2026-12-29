import CriticalFK.P602Plan

/-! Transfer of the samplewise sphere identity to the explicit window law. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P710
open S01 S49 P602

theorem planeSample_probability (hends : S01.P2_6_ends) :
    IsProbabilityMeasure P54.planeSampleLaw := by
  apply (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk (P49.measurable_pt.comp measurable_snd)).aemeasurable).mp
  change IsProbabilityMeasure (P54.planeSampleLaw.map (fun p => (p.1, pt p.2)))
  rw [P54.planeSampleLaw_map_sphere]
  exact hends.1

/-- The two remaining inputs are readout measurability and the identity on
the original samples. Standard Borel transfer avoids assuming that an
uncountable field identity is a measurable event. -/
theorem Gap4_of_samples
    (hm : S01.P2_6_ends → AEMeasurable windowReadout windowSamples)
    (hp : S01.P2_6_ends → ∀ᵐ p ∂windowSamples,
      StateOf (windowReadout p).1 (windowReadout p).2.1 (windowReadout p).2.2) :
    P602.Gap4 := by
  intro hends
  letI : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  letI : StandardBorelSpace CField := LQGMetric.standardBorelSpace_distOn deletedPlane
  letI : PolishSpace MoT.HalfPath := LQGMetric.polishSpace_continuousMap _ _
  letI : MetricSpace ST2.Sphere := Lib.CurveBorel.sphMetric
  letI : SecondCountableTopology ST2.Sphere := Lib.CurveBorel.sph_secondCountable
  letI : MetricSpace ST2.SphereProbability := TopologicalSpace.metrizableSpaceMetric _
  letI : CompleteSpace ST2.SphereProbability := complete_of_compact
  letI : BorelSpace ST2.State := ⟨rfl⟩
  letI := planeSample_probability hends
  haveI : SFinite windowSamples := by unfold windowSamples; infer_instance
  exact MoT.S15O3.ae_map_law (hm hends) (hp hends)

end CriticalFK.P710

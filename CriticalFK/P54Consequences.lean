import CriticalFK.P54Local
import CriticalFK.P11MeasurableScalar

/-! Consequences of the sampled-plane local law, with the exact chart domains
used in P2.9. These are assembly lemmas, not additional premises for P2.9. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P54
open S01

theorem measurable_stateField (U : Window) :
    Measurable (fun s : ST2.State => restrictField U (ST2.localField 2 s.1)) :=
  (Lib.N2_3R.measurable_restrictField le_top).comp
    ((P11.measurable_localField 2).comp continuous_fst.measurable)

theorem sampledPlaneLaw_probability : IsProbabilityMeasure sampledPlaneLaw :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_stateField sampledPlaneWindow).aemeasurable).2 inferInstance

theorem restricted_sampledPlaneLaw (U : Window) (hU : U ≤ sampledPlaneWindow) :
    sampledPlaneLaw.map (restrictField U) =
      (ST2.Pcrit : Measure ST2.State).map
        (fun s => restrictField U (ST2.localField 2 s.1)) := by
  rw [sampledPlaneLaw, Measure.map_map (Lib.N2_3R.measurable_restrictField hU)
    (measurable_stateField sampledPlaneWindow)]
  congr 1
  funext s
  exact MoT.S03S2.rest_rest hU le_top _

theorem sampled_fixed_chart (hcov : S01.E2_2)
    (hloc : LocalAC sampledPlaneWindow sampledPlaneLaw)
    (U V : Window) (hU : U ≤ sampledPlaneWindow)
    (f : ℂ → ℂ) (hf : MoT.ConfOnto f V U) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      (criticalChaos (MoT.chg 2 V f (restrictField U (ST2.localField 2 s.1)))).map f =
        criticalChaos (restrictField U (ST2.localField 2 s.1)) := by
  haveI := sampledPlaneLaw_probability
  haveI : IsProbabilityMeasure (sampledPlaneLaw.map (restrictField U)) :=
    (Measure.isProbabilityMeasure_map_iff
      (Lib.N2_3R.measurable_restrictField hU).aemeasurable).2 inferInstance
  have h := hcov U V (sampledPlaneLaw.map (restrictField U)) inferInstance
    (localAC_restrict hloc U hU) f hf
  rw [restricted_sampledPlaneLaw U hU] at h
  exact ae_of_ae_map (measurable_stateField U).aemeasurable h

theorem sampled_restriction (hlim : S01.L2_2)
    (hloc : LocalAC sampledPlaneWindow sampledPlaneLaw)
    (U : Window) (hU : U ≤ sampledPlaneWindow) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      criticalChaos (restrictField U (ST2.localField 2 s.1)) =
        (criticalChaos (restrictField sampledPlaneWindow (ST2.localField 2 s.1))).restrict
          (points U) := by
  have h := (hlim _ _ sampledPlaneLaw_probability hloc).2.1 U hU
  have h' := ae_of_ae_map (measurable_stateField sampledPlaneWindow).aemeasurable h.2
  simpa only [MoT.S03S2.rest_rest hU le_top] using h'

theorem nondegenerate_of_fieldMarginal (P : ST2.Law)
    (h : ∀ H : ST2.HMinusOne, fieldMarginal P ≠ Measure.dirac H) :
    ST2.Nondegenerate P := by
  intro s hs
  apply h s.1
  rw [fieldMarginal, hs, Measure.map_dirac' continuous_fst.measurable]

theorem criticalArea_of_exists
    (h : ∃ A : ST2.HMinusOne → Measure ST2.Sphere, ST2.AreaRealization ST2.Pcrit A) :
    ST2.AreaRealization ST2.Pcrit ST2.criticalArea :=
  Classical.epsilon_spec h

theorem areaRealization_ae_eq {P : ST2.Law}
    {A B : ST2.HMinusOne → Measure ST2.Sphere}
    (hA : ST2.AreaRealization P A) (hB : ST2.AreaRealization P B) :
    ∀ᵐ s ∂(P : Measure ST2.State), A s.1 = B s.1 := by
  filter_upwards [hA.equals_nu, hB.equals_nu] with s ha hb
  exact ha.trans hb.symm

end CriticalFK.P54

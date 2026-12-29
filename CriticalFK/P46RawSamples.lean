import CriticalFK.P46FiniteProducts
import CriticalFK.P46ChartReads
import CriticalFK.P54CylinderBase
import CriticalFK.P46AllWindows

/-! A common cylinder sampling space for every ordered subtriple. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P46
open S01 ST2

theorem measurable_criticalCylinderState : Measurable criticalCylinderState :=
  measurable_state_pair
    ((P49.measurable_roundCylinderScalar 2).comp
      (P47.measurable_criticalCylinderField P51.measurable_lateralCritical))
    ((Measure.measurable_map pt P49.measurable_pt).comp
      P51.measurable_normalizedCylinderArea)

def rawArea (ω : ShapeSample) : Measure Sphere := (criticalCylinderState ω).2

theorem measurable_rawArea : Measurable rawArea :=
  P49.state_area_measurable.comp measurable_criticalCylinderState

instance rawArea_probability (ω : ShapeSample) : IsProbabilityMeasure (rawArea ω) :=
  (criticalCylinderState ω).2.prop

def rawSampleLaw (k : ℕ) : Measure (ShapeSample × (Fin k → Sphere)) :=
  shapeLaw.bind (sampleKernel k rawArea)

theorem measurable_rawKernel (k : ℕ) : Measurable (sampleKernel k rawArea) :=
  P51.measurable_sampleKernel measurable_rawArea (fun ω => (measure_univ (μ := rawArea ω)).le) k

instance rawSampleLaw_probability (k : ℕ) : IsProbabilityMeasure (rawSampleLaw k) := by
  apply isProbabilityMeasure_bind (measurable_rawKernel k).aemeasurable
  exact ae_of_all _ fun ω =>
    (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2
      (P48.iidSamples_probability k (rawArea ω))

theorem rawSampleLaw_fst (k : ℕ) : (rawSampleLaw k).map Prod.fst = shapeLaw :=
  sampleLaw_fst shapeLaw rawArea measurable_rawArea (fun _ => inferInstance) k

theorem rawSampleLaw_subtuple {k l : ℕ} (t : Fin l → Fin k) (ht : Function.Injective t) :
    (rawSampleLaw k).map (fun xp => (xp.1, fun i => xp.2 (t i))) = rawSampleLaw l :=
  sampleLaw_subtuple shapeLaw rawArea measurable_rawArea (fun _ => inferInstance) t ht

theorem rawSampleLaw_three (h6 : S01.P2_6) : rawSampleLaw 3 = tripleSampleLaw := by
  apply Measure.bind_congr_right
  filter_upwards [P54.criticalCylinderState_area_of_limit h6] with ω hω
  haveI := P49.normalizedCylinderArea_finite ω
  change (iidSamples 3 (rawArea ω)).map _ = _
  rw [P49.threeAreaMarks_eq_pi]
  rw [rawArea, hω]

theorem measurable_tripleMarkedState : Measurable tripleMarkedState :=
  measurable_resampledState.comp
    ((measurable_criticalCylinderState.comp measurable_fst).prodMk measurable_snd)

def rawMarkedState {k : ℕ} (t : Fin 3 → Fin k)
    (x : ShapeSample × (Fin k → Sphere)) : State :=
  resampledState (criticalCylinderState x.1) (fun i => x.2 (t i))

theorem measurable_rawMarkedState {k : ℕ} (t : Fin 3 → Fin k) :
    Measurable (rawMarkedState t) :=
  measurable_resampledState.comp ((measurable_criticalCylinderState.comp measurable_fst).prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply (t i)).comp measurable_snd))

theorem rawMarkedState_law (h6 : S01.P2_6) {k : ℕ} (t : Fin 3 → Fin k)
    (ht : Function.Injective t) :
    (rawSampleLaw k).map (rawMarkedState t) = (Pcrit : Measure State) := by
  have hh : (Pcrit : Measure State) = tripleSampleLaw.map tripleMarkedState :=
    h6.2.2.2.2.1.symm
  rw [hh, ← rawSampleLaw_three h6, ← rawSampleLaw_subtuple t ht,
    Measure.map_map measurable_tripleMarkedState
      (measurable_fst.prodMk (Measurable.of_eval fun i =>
        (measurable_pi_apply (t i)).comp measurable_snd))]
  rfl

theorem rawMarkedState_ae (h6 : S01.P2_6) {k : ℕ} (t : Fin 3 → Fin k)
    (ht : Function.Injective t) {E : State → Prop}
    (hE : ∀ᵐ s ∂(Pcrit : Measure State), E s) :
    ∀ᵐ x ∂rawSampleLaw k, E (rawMarkedState t x) := by
  rw [← rawMarkedState_law h6 t ht] at hE
  exact ae_of_ae_map (measurable_rawMarkedState t).aemeasurable hE

end CriticalFK.P46

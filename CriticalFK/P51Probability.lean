import CriticalFK.P51Sampling
import CriticalFK.P50FieldBasics

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P51
open S01

theorem measurable_translatedCriticalField : Measurable translatedCriticalField := by
  have hF : Measurable criticalCylinderField :=
    P47.measurable_criticalCylinderField measurable_lateralCritical
  have hp : Measurable (fun x : ShapeSample × ℝ => (criticalCylinderField x.1, x.2)) :=
    (hF.comp measurable_fst).prodMk measurable_snd
  unfold translatedCriticalField
  change Measurable ((fun p : CylinderField × ℝ => translateCylinder p.2 p.1) ∘
    (fun x : ShapeSample × ℝ => (criticalCylinderField x.1, x.2)))
  exact P50.measurable_translate.comp hp

theorem measurable_jointPin {m : ℕ} (V : Fin m → Window) (ρ : ∀ i, Test (V i))
    (hV : ∀ i, V i ≤ deletedPlane) : Measurable (jointPin V ρ (U := deletedPlane)) := by
  apply Measurable.of_eval
  intro i
  have hp : Measurable (pin (ρ i)) :=
    Lib.N25_2.measurable_shiftMap.comp
      (measurable_id.prodMk (LQGMetric.measurable_distOn_apply (ρ i)).neg)
  exact hp.comp (Lib.N2_3R.measurable_restrictField (hV i))

theorem measurable_observationSampleMap {k m : ℕ} (V : Fin m → Window)
    (ρ : ∀ i, Test (V i)) (hV : ∀ i, V i ≤ deletedPlane) :
    Measurable (fun x : (ShapeSample × ℝ) × (Fin k → ℂ) =>
      (jointPin V ρ (translatedCriticalField x.1), x.2)) :=
  (((measurable_jointPin V ρ hV).comp measurable_translatedCriticalField).comp
    measurable_fst).prodMk measurable_snd

theorem sampleKernel_univ {X E : Type} [MeasurableSpace X] [MeasurableSpace E]
    (k : ℕ) (M : X → Measure E) [∀ x, IsFiniteMeasure (M x)] (x : X) :
    sampleKernel k M x univ = (M x univ) ^ k := by
  simp [sampleKernel, iidSamples, Measure.map_apply measurable_prodMk_left,
    Measure.pi_univ]

theorem observationSampleLaw_univ {k m : ℕ} (q : ℝ → ℝ)
    (V : Fin m → Window) (ρ : ∀ i, Test (V i)) (hV : ∀ i, V i ≤ deletedPlane) :
    observationSampleLaw k m q V ρ univ =
      ∫⁻ x, (translatedCriticalArea x univ) ^ k ∂translatedLaw shapeLaw q := by
  haveI (x : ShapeSample × ℝ) : IsFiniteMeasure (translatedCriticalArea x) :=
    ⟨(translatedCriticalArea_le_one x).trans_lt ENNReal.one_lt_top⟩
  rw [observationSampleLaw, Measure.map_apply (measurable_observationSampleMap V ρ hV)
    MeasurableSet.univ, preimage_univ,
    Measure.bind_apply MeasurableSet.univ (sampleKernel_measurable k).aemeasurable]
  simp only [sampleKernel_univ]

theorem smoothDensity_probability {q : ℝ → ℝ} (hq : SmoothTranslationDensity q) :
    IsProbabilityMeasure (volume.withDensity (fun s => ENNReal.ofReal (q s))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hq.2.2.1
      (ae_of_all _ fun s => (hq.2.1 s).le), hq.2.2.2, ENNReal.ofReal_one]

/-- The probability clause reduces to the almost-sure normalization of the
underlying cylinder area; no sampling-patch event is conditioned on. -/
theorem observationSampleLaw_probability
    (harea : ∀ᵐ ω ∂shapeLaw, IsProbabilityMeasure (normalizedCylinderArea ω))
    {q : ℝ → ℝ} (hq : SmoothTranslationDensity q) (k m : ℕ)
    (V : Fin m → Window) (ρ : ∀ i, Test (V i)) (hV : ∀ i, V i ≤ deletedPlane) :
    IsProbabilityMeasure (observationSampleLaw k m q V ρ) := by
  haveI := smoothDensity_probability hq
  haveI : IsProbabilityMeasure (translatedLaw shapeLaw q) := by
    unfold translatedLaw
    infer_instance
  have ha : ∀ᵐ x ∂translatedLaw shapeLaw q, IsProbabilityMeasure (translatedCriticalArea x) := by
    have he : ∀ᵐ x ∂translatedLaw shapeLaw q, IsProbabilityMeasure (normalizedCylinderArea x.1) :=
      Measure.quasiMeasurePreserving_fst.ae harea
    filter_upwards [he] with x hx
    haveI := hx
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_const.mul measurable_id).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure ((translatedLaw shapeLaw q).bind
      (sampleKernel k translatedCriticalArea)) := by
    apply isProbabilityMeasure_bind (sampleKernel_measurable k).aemeasurable
    filter_upwards [ha] with x hx
    haveI := hx
    haveI : IsProbabilityMeasure (iidSamples k (translatedCriticalArea x)) := by
      unfold iidSamples
      infer_instance
    exact (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2
      (show IsProbabilityMeasure (iidSamples k (translatedCriticalArea x)) from inferInstance)
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_observationSampleMap V ρ hV).aemeasurable).2 inferInstance

#print axioms measurable_translatedCriticalField
#print axioms observationSampleLaw_univ
#print axioms observationSampleLaw_probability

end CriticalFK.P51

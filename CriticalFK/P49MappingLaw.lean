import CriticalFK.P49SampleConvergence
import CriticalFK.P49NormalizationContinuity
import Mathlib.MeasureTheory.Measure.Portmanteau

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P49
open ST2 S01

theorem probability_map_tendsto_ae {ι E F : Type} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F] [Inhabited F]
    {l : Filter ι} [l.IsCountablyGenerated] {P : ι → ProbabilityMeasure E}
    {Q : ProbabilityMeasure E} {f : E → F} (hf : Measurable f)
    (hc : ∀ᵐ x ∂(Q : Measure E), ContinuousAt f x)
    (ht : Tendsto P l (𝓝 Q)) :
    Tendsto (fun i => probabilityVersion ((P i : Measure E).map f)) l
      (𝓝 (probabilityVersion ((Q : Measure E).map f))) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro C hC
  have he (μ : ProbabilityMeasure E) :
      (probabilityVersion ((μ : Measure E).map f) : Measure F) C =
        (μ : Measure E) (f ⁻¹' C) := by
    rw [probabilityVersion_exact _ (Measure.isProbabilityMeasure_map_iff hf.aemeasurable |>.mpr
      inferInstance), Measure.map_apply hf hC.measurableSet]
  simp only [he]
  calc
    limsup (fun i => (P i : Measure E) (f ⁻¹' C)) l ≤
        limsup (fun i => (P i : Measure E) (closure (f ⁻¹' C))) l :=
      limsup_le_limsup (Eventually.of_forall fun i => measure_mono subset_closure)
    _ ≤ (Q : Measure E) (closure (f ⁻¹' C)) :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht isClosed_closure
    _ ≤ (Q : Measure E) (f ⁻¹' C) := by
      apply measure_mono_ae
      filter_upwards [hc] with x hx
      intro hxC
      have hm := mem_closure_image hx hxC
      exact hC.closure_eq ▸ closure_mono (image_preimage_subset f C) hm

theorem isOpen_distinctMarks : IsOpen {p : Fin 3 → Sphere | DistinctMarks p} := by
  have he : {p : Fin 3 → Sphere | DistinctMarks p} =
      ⋂ i : Fin 3, ⋂ j : Fin 3, {p | p i ≠ p j ∨ i = j} := by
    ext p
    simp only [mem_iInter, mem_ofPred_eq, DistinctMarks, Function.Injective]
    exact forall₂_congr fun i j => by tauto
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

theorem isOpen_goodChargedSample : IsOpen goodChargedSample :=
  (isOpen_ne_fun (continuous_fst.comp continuous_fst) continuous_const).inter
    (isOpen_distinctMarks.preimage continuous_snd)

def safeNormalize : ChargedSample → State :=
  goodChargedSample.piecewise normalizeChargedSample (fun _ => default)

theorem safeNormalize_eq {x : ChargedSample} (hx : x ∈ goodChargedSample) :
    safeNormalize x = normalizeChargedSample x := if_pos hx

theorem measurable_safeNormalize (h : S01.U2_4_Pullback) : Measurable safeNormalize :=
  (continuousOn_normalizeChargedSample h).measurable_piecewise continuousOn_const
    measurableSet_goodChargedSample

theorem continuousAt_safeNormalize (h : S01.U2_4_Pullback)
    {x : ChargedSample} (hx : x ∈ goodChargedSample) : ContinuousAt safeNormalize x := by
  apply ((continuousOn_normalizeChargedSample h x hx).continuousAt
    (isOpen_goodChargedSample.mem_nhds hx)).congr_of_eventuallyEq
  filter_upwards [isOpen_goodChargedSample.mem_nhds hx] with y hy
  exact safeNormalize_eq hy

theorem map_bind_measurable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (P : Measure A) {K : A → Measure B} {f : B → C}
    (hK : Measurable K) (hf : Measurable f) :
    (P.bind K).map f = P.bind (fun a => (K a).map f) := by
  rw [Measure.bind, ← Measure.join_map_map hf,
    Measure.map_map (Measure.measurable_map f hf) hK]
  rfl

theorem bind_map_measurable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (P : Measure A) {f : A → B} {K : B → Measure C}
    (hf : Measurable f) (hK : Measurable K) :
    (P.map f).bind K = P.bind (fun a => K (f a)) := by
  rw [Measure.bind, Measure.map_map hK hf]
  rfl

end CriticalFK.P49

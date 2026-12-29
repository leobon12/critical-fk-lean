import CriticalFK.P03FreshCharts
import CriticalFK.P48SamplingBase
import CriticalFK.S01StatementsLimit

/-! The finite product and ordered-triple sampling conventions agree exactly. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P03
open ST2 S02

theorem measurePreserving_triple {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] :
    MeasurePreserving (fun p : Fin 3 → E => (p 0, (p 1, p 2)))
      (Measure.pi fun _ : Fin 3 => μ) (μ.prod (μ.prod μ)) :=
  ((MeasurePreserving.id μ).prod (measurePreserving_piFinTwo (fun _ : Fin 2 => μ))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 0)

theorem threeAreaMarks_eq_iidSamples (μ : Measure Sphere) [SigmaFinite μ] :
    threeAreaMarks μ = S01.iidSamples 3 μ := by
  have hm : Measurable (fun p : Sphere × (Sphere × Sphere) =>
      (![p.1, p.2.1, p.2.2] : Fin 3 → Sphere)) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;> fun_prop
  rw [threeAreaMarks, ← (measurePreserving_triple μ).map_eq,
    Measure.map_map hm (measurePreserving_triple μ).measurable]
  have he : (fun p : Sphere × (Sphere × Sphere) =>
      (![p.1, p.2.1, p.2.2] : Fin 3 → Sphere)) ∘
      (fun p : Fin 3 → Sphere => (p 0, (p 1, p 2))) = id := by
    funext p i
    fin_cases i <;> rfl
  rw [he, Measure.map_id]
  rfl

theorem stateAndMarks_eq_finite : stateAndMarks Pcrit = stateAndFiniteMarks 3 := by
  unfold stateAndMarks stateAndFiniteMarks S01.sampleKernel
  congr 1
  funext s
  rw [threeAreaMarks_eq_iidSamples]

theorem ae_sampled_fresh_charts (hm : S02.C2_15_sample_measurable) :
    ∀ᵐ sp ∂stateAndMarks Pcrit,
      DistinctMarks sp.2 ∧ marks ⊆ normalizingMap sp.2 '' punctured ∧
        ST2.punctured ∪ normalizingMap sp.2 '' ST2.punctured = univ := by
  rw [stateAndMarks_eq_finite]
  exact ae_fresh_charts_cover hm

/-- Resampling transports every conull state property, including properties
whose displayed predicate has not itself been proved measurable. -/
theorem ae_resampled_state (h6 : S01.P2_6) {E : State → Prop}
    (hE : ∀ᵐ s ∂(Pcrit : Measure State), E s) :
    ∀ᵐ sp ∂stateAndFiniteMarks 3, E (resampledState sp.1 sp.2) := by
  have hr : ResamplingInvariant Pcrit := h6.2.2.2.2.2.2.2
  rw [← hr.stationary] at hE
  have he := ae_of_ae_map hr.measurable_resampling hE
  rwa [stateAndMarks_eq_finite] at he

theorem ae_second_regular_chart (h6 : S01.P2_6)
    (hm : S02.C2_15_sample_measurable) {E : State → Prop}
    (hE : ∀ᵐ s ∂(Pcrit : Measure State), E s) :
    ∀ᵐ sp ∂stateAndFiniteMarks 3,
      E (resampledState sp.1 sp.2) ∧
      marks ⊆ normalizingMap sp.2 '' punctured ∧
      ST2.punctured ∪ normalizingMap sp.2 '' ST2.punctured = univ := by
  filter_upwards [ae_resampled_state h6 hE, ae_fresh_charts_cover hm] with sp he hc
  exact ⟨he, hc.2⟩

end CriticalFK.P03

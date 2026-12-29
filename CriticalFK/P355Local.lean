import CriticalFK.S16StatementsLocality
import IGBlueprint.Lib.N27_5DrawRows
import Mathlib.Probability.Independence.InfinitePi

/-! P355: `S16.U8_8a`, the retained inner and exterior readings in one product law, without hypotheses. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P355

theorem measurable_readout {F Y : Type} [MeasurableSpace F] [MeasurableSpace Y] (K : ℕ → Kernel F Y) [∀ i, IsMarkovKernel (K i)] :
    Measurable fun f => (Measure.infinitePi fun i => K i f).map fun z => (f, z) := by
  let κ : Kernel F (ℕ → Y) := ⟨fun f => Measure.infinitePi fun i => K i f, Lib.N27_5.measurable_infinitePi_kernel K⟩
  have hκ : IsMarkovKernel κ := ⟨fun f => by change IsProbabilityMeasure (Measure.infinitePi fun i => K i f); infer_instance⟩
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h : ∀ f, ((Measure.infinitePi fun i => K i f).map fun z => (f, z)) s = κ f (Prod.mk f ⁻¹' s) := fun f =>
    Measure.map_apply measurable_prodMk_left hs
  simp only [h]
  exact Kernel.measurable_kernel_prodMk_left hs

theorem readout_fst {F Y : Type} [MeasurableSpace F] [MeasurableSpace Y] (μ : Measure F) (K : ℕ → Kernel F Y)
    [∀ i, IsMarkovKernel (K i)] : (S16.productReadout μ K).map Prod.fst = μ := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, S16.productReadout,
    Measure.bind_apply (measurable_fst hs) (measurable_readout K).aemeasurable, ← lintegral_indicator_one hs]
  refine lintegral_congr fun f => ?_
  rw [Measure.map_apply measurable_prodMk_left (measurable_fst hs)]
  by_cases h : f ∈ s
  · have e : (Prod.mk f ⁻¹' (Prod.fst ⁻¹' s) : Set (ℕ → Y)) = univ := by ext z; simp [h]
    rw [e, measure_univ, indicator_of_mem h]; rfl
  · have e : (Prod.mk f ⁻¹' (Prod.fst ⁻¹' s) : Set (ℕ → Y)) = ∅ := by ext z; simp [h]
    rw [e, measure_empty, indicator_of_notMem h]

/-- **U8.8a.** -/
theorem U8_8a_of : S16.U8_8a := by
  intro F Y _ _ _ μ _ modified inner outer _ _ _ useInner h
  refine ⟨?_, ae_of_all _ fun f => ?_, readout_fst μ modified⟩
  · refine Measure.bind_congr_right ?_
    filter_upwards [h] with f hf
    have e : (fun i => modified i f) = fun i => (if useInner i then inner i else outer i) f := by
      funext i; rw [hf i]; split_ifs <;> rfl
    rw [e]
  · have hp : ∀ i, IsProbabilityMeasure (if useInner i then inner i f else outer i f) := fun i => by
      split_ifs <;> infer_instance
    exact iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id

end CriticalFK.P355
#print axioms CriticalFK.P355.U8_8a_of

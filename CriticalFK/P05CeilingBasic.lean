import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
open MeasureTheory Set Filter Topology

namespace CriticalFK.P05

/-- The cutoff probabilities tend to one whenever a finite random ceiling
exists. Continuity from below does not require the individual sets measurable. -/
lemma tendsto_ceiling_probability {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : I → Ω → ℝ)
    (hb : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ i, X i ω ≤ C) :
    Tendsto (fun C : ℝ => P {ω | ∀ i, X i ω ≤ C}) atTop (𝓝 1) := by
  have he : (⋃ C : ℝ, {ω | ∀ i, X i ω ≤ C}) =ᵐ[P] univ := by
    filter_upwards [hb] with ω hω
    apply propext
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    exact hω
  have hm : Monotone (fun C : ℝ => {ω | ∀ i, X i ω ≤ C}) := by
    intro a b hab ω hω i
    exact (hω i).trans hab
  simpa only [Function.comp_def, measure_congr he, measure_univ] using
    (tendsto_measure_iUnion_atTop (μ := P) hm)

end CriticalFK.P05

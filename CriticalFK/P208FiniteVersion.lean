import CriticalFK.P208LoopMarkov
import MoT.S27F2A
import Mathlib.Probability.Kernel.WithDensity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace CriticalFK.P208

/-- Set infinite-mass junk values of a kernel to zero. Every finite
conditional count is retained, without imposing a uniform bound. -/
def finitePart {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (K : Kernel X Z) : Kernel X Z :=
  K.piecewise (measurableSet_lt (g := fun _ => (∞ : ℝ≥0∞))
    (K.measurable_coe .univ) measurable_const) 0

theorem finitePart_apply {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (K : Kernel X Z) (x : X) :
    finitePart K x = if K x univ < ∞ then K x else 0 := rfl

instance finitePart_finite {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (K : Kernel X Z) (x : X) : IsFiniteMeasure (finitePart K x) := by
  rw [finitePart_apply]
  split_ifs with h
  · exact ⟨h⟩
  · infer_instance

instance finitePart_sfinite {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (K : Kernel X Z) : IsSFiniteKernel (finitePart K) :=
  MoT.S27F2.isSFiniteKernel_of_finite _ fun x => measure_ne_top _ _

theorem finitePart_eq {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (K : Kernel X Z) {x : X} (h : K x univ < ∞) : finitePart K x = K x := by
  rw [finitePart_apply, if_pos h]

theorem finitePart_congr {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {K : Kernel X Z} {L : Kernel Y Z} {x : X} {y : Y}
    (h : K x = L y) : finitePart K x = finitePart L y := by
  simp only [finitePart_apply, h]

/-- Restrict a kernel to an event involving both its input and output. -/
def eventKernel {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (K : Kernel X Z) [IsSFiniteKernel K] (E : Set (X × Z)) : Kernel X Z :=
  K.withDensity fun x z => E.indicator (fun _ => (1 : ℝ≥0∞)) (x, z)

theorem eventKernel_apply {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (K : Kernel X Z) [IsSFiniteKernel K] {E : Set (X × Z)}
    (hE : MeasurableSet E) (x : X) :
    eventKernel K E x = (K x).restrict (Prod.mk x ⁻¹' E) := by
  have hm : Measurable (Function.uncurry (fun x z =>
      E.indicator (fun _ => (1 : ℝ≥0∞)) (x, z))) :=
    measurable_const.indicator hE
  rw [eventKernel, Kernel.withDensity_apply _ hm]
  convert withDensity_indicator_one (μ := K x)
    (hE.preimage measurable_prodMk_left) using 1
  congr 1

instance eventKernel_sfinite {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (K : Kernel X Z) [IsSFiniteKernel K] (E : Set (X × Z)) :
    IsSFiniteKernel (eventKernel K E) := by
  apply Kernel.IsSFiniteKernel.withDensity
  intro x z
  by_cases h : (x, z) ∈ E <;> simp [h]

/-- Restricting the experiment is exactly restricting its kernel on the
same measurable event. -/
theorem compProd_eventKernel {X Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ] (K : Kernel X Z) [IsSFiniteKernel K]
    {E : Set (X × Z)} (hE : MeasurableSet E) :
    μ.compProd (eventKernel K E) = (μ.compProd K).restrict E := by
  ext S hS
  rw [Measure.compProd_apply hS, Measure.restrict_apply hS,
    Measure.compProd_apply (hS.inter hE)]
  apply lintegral_congr
  intro x
  rw [eventKernel_apply K hE, Measure.restrict_apply
    (hS.preimage measurable_prodMk_left)]
  rfl

end CriticalFK.P208

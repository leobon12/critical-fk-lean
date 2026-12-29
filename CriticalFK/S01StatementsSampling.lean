import CriticalFK.S01DefsSampling

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S01

/-- U2.4-Sampling, p.17: on every compact metric space finite iid sampling
is a Borel weakly continuous kernel; appending samples is continuous jointly
with an arbitrary metric-space observable. Atomless samples do not collide and
avoid every fixed null set. k=0 is included.
from: product continuous tests, Stone–Weierstrass, Tonelli. -/
def U2_4_Sampling : Prop :=
  ∀ (E : Type) [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    [Inhabited E],
    letI : MeasurableSpace (ProbabilityMeasure E) := borel (ProbabilityMeasure E)
    letI : BorelSpace (ProbabilityMeasure E) := ⟨rfl⟩
    ∀ k : ℕ,
      Measurable (fun μ : ProbabilityMeasure E => iidSamples k (μ : Measure E)) ∧
      Continuous (fun μ : ProbabilityMeasure E =>
        ST2.probabilityVersion (iidSamples k (μ : Measure E))) ∧
      (∀ μ : ProbabilityMeasure E, (∀ x, (μ : Measure E) {x} = 0) →
        ∀ N : Set E, MeasurableSet N → (μ : Measure E) N = 0 →
          ∀ᵐ z ∂iidSamples k (μ : Measure E), Function.Injective z ∧ ∀ i, z i ∉ N) ∧
      ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Inhabited X],
        let area : X × ProbabilityMeasure E → Measure E := fun x => x.2
        Measurable (sampleKernel k area) ∧
        (∀ P : ProbabilityMeasure (X × ProbabilityMeasure E),
          IsProbabilityMeasure ((P : Measure (X × ProbabilityMeasure E)).bind (sampleKernel k area))) ∧
        Continuous (fun P : ProbabilityMeasure (X × ProbabilityMeasure E) =>
          ST2.probabilityVersion ((P : Measure (X × ProbabilityMeasure E)).bind (sampleKernel k area)))

end CriticalFK.S01

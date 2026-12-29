import CriticalFK.S13DefsFiniteReference
import CriticalFK.S13StatementsReference

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.S13

/-- D7.14-terminals, pp.120–121. Given exact completed coordinates, the terminal
fillings are the true critical disks, independently with their degree tags.
from: L3.2, E3.3; D7.14. Zero-degree point disks remain part of the exact law. -/
def D7_14_terminals : Prop :=
  ∀ (t : ℕ) (degree : Fin t → ℕ),
    normalizeOr (fun _ => (⟨0, S03.pointDisk⟩ : TaggedDisk))
      (atomicLaw (fun ds : Fin t → TaggedDisk =>
        ∏ j, terminalAtomMass (some (degree j)) (ds j))) =
    Measure.pi (fun j => (S03.criticalDisk (degree j)).map (Sigma.mk (degree j)))

/-- D7.14-counts, p.120. Positive count densities at the clock/perimeter scale
have finite positive normalizers. No assertion is made at the junk scale zero.
from: Gaussian summability; F05 peeling clock positivity for P>1. -/
def D7_14_counts : Prop :=
  ∀ scale : ℝ, 0 < scale →
    0 < ∑' n, positiveCountMass scale n ∧ (∑' n, positiveCountMass scale n) < ∞

/-- D7.14-local-fiber, p.120. Completion is literally the Gaussian on the
supplied EXACT fiber; no actual-map support test is imposed during sampling.
from: finiteReferenceRecipe and completionLaw, by unfolding. -/
def D7_14_local_fiber : Prop :=
  ∀ (Decoration : Type) (s r d t : ℕ)
    (dec : S08.RawMove → Decoration → ℝ≥0∞)
    (F : RawReferenceStage Decoration s r → Set (Fin d → ℤ))
    (degree : (Fin d → ℤ) → Fin t → Option ℕ)
    (cemetery a : RawReferenceStage Decoration s r) (mean : Fin d → ℝ) (σ P : ℝ),
    completionLaw (finiteReferenceRecipe s r d t dec F degree cemetery mean σ) P a =
      fiberLaw (F a) P σ mean

/-- D7.14-extraction, pp.120–122. One subsequence simultaneously extracts the
reference laws for all countably many local types and ALL their coded readouts.
The limiting pair laws here are the `reference` laws used by ChartExperiment;
they are not freely chosen substitutes for the finite sampler.
from: D7.14, U7.4-gaussian, P5.11, P5.17, compatible-test tightness.
Repair G1/G6: the readout carriers have their specified product/J1 topology;
measurability and joint extraction are conclusions, not fields of the recipe. -/
def D7_14_extraction {Types A O D S U : Type} [Countable Types]
    [MeasurableSpace A] [MeasurableSpace O] [MeasurableSpace D]
    [MeasurableSpace S] [MeasurableSpace U] [TopologicalSpace S] [TopologicalSpace U]
    (recipe : Types → ReferenceRecipe A O D) (P : ℕ → ℝ)
    (readout : Types → ℕ → ((A × O) × D) → S × U) : Prop :=
  (∀ t j, Measurable (readout t j)) ∧
  ∃ (index : ℕ → ℕ) (μ : Types → Measure (S × U)), StrictMono index ∧
    ∀ t, IsProbabilityMeasure (μ t) ∧
      S03.WeakLimit (fun j => (referenceExperiment (recipe t) (P (index j))).map
        (readout t (index j))) (μ t)

end CriticalFK.S13

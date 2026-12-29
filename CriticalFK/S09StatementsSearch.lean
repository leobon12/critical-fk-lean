import CriticalFK.S09DefsSearch
import CriticalFK.S09DefsMarked

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S09

/-- Concrete measurable selection for U5.18d. The fixed countable family
and the acceptance predicate are explicit, and success follows from a
strictly better feasible positive homeomorphism. No random choice is made
at the family-selection stage. from: PositiveHomeomorphismDensity,
MeasurableFirstSearch, compact uniform topology. -/
def SphericalSearchCorrect : Prop :=
  DensePositiveFamily sphericalSearchFamily ∧
  (∀ ε : ℝ, @Measurable _ _ (borel _) _ (fun G => comparisonIndex G ε)) ∧
  ∀ (G : C(ST3.Sphere, ST3.Sphere)) (ε : ℝ), 0 < ε →
    (∃ f : ST3.Sphere ≃ₜ ST3.Sphere,
      ContinuousMap.Homotopic (ContinuousMap.id ST3.Sphere) ⟨f, f.continuous⟩ ∧
      ∀ x, ST3.rho (f x) (G x) < ε / 2) →
    (comparisonIndex G ε).isSome ∧
    ContinuousMap.Homotopic (ContinuousMap.id ST3.Sphere)
      ⟨searchedComparison G ε, (searchedComparison G ε).continuous⟩ ∧
    ∀ x, ST3.rho (searchedComparison G ε x) (G x) < ε

/-- Well-formedness of the actual comparison laws and cut readouts. Finite
window masses are conclusions; the total unwindowed counting law need not
be finite. from: P3_1, T1_1, P5_9, S03 central ring surgery. -/
def ComparisonLawRegularity : Prop :=
  (∀ n, IsProbabilityMeasure (finiteSphereLaw n)) ∧
  IsProbabilityMeasure sphereSamplingLaw ∧
  Measurable markedDegree ∧ (∀ side, Measurable (fun x => markedFillingArea x side)) ∧
  ∀ a b : ℝ, 0 < a → a < b →
    (∀ n, IsFiniteMeasure (finiteWindowLaw a b n)) ∧
    IsFiniteMeasure (sphereWindowLaw a b)

end CriticalFK.S09

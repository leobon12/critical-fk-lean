import CriticalFK.S02DefsAnnuli

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

/-- The metric class on which winding-loop compactness applies. Its Borelness
is a separate proposition, not an assumed structure field. -/
def ValidInternalMetric (d : P02.Distance annulusB) : Prop :=
  P02.IsLocalLengthMetric d ∧ ∀ x y : annulusB, d (x, y) < ⊤

/-- Sufficient local tests with an explicit false default on invalid codes.
This repair is needed because L2.10 controls metric validity almost surely,
whereas the sufficient event is required to be Borel on the whole field space. -/
def measurableAnnulusTestEvent (M : P02.MetricRule) (f g : ℂ → ℂ)
    (p : ℂ) (r δ C : ℝ) (u : ℂ → ℝ) : Set (Fld annulusA) :=
  {h | ValidInternalMetric (M annulusB (oldAnnulusInput h u)) ∧
    ValidInternalMetric (M annulusB (newAnnulusInput h u f g p r)) ∧
    h ∈ annulusTestEvent M f g p r δ C u}

theorem guarded_test_implies_tests (M : P02.MetricRule) (f g : ℂ → ℂ)
    (p : ℂ) (r δ C : ℝ) (u : ℂ → ℝ) :
    measurableAnnulusTestEvent M f g p r δ C u ⊆ annulusTestEvent M f g p r δ C u :=
  fun _ h => h.2.2

/-- Continuous additions are coded on A, with an explicit outside-zero extension.
Their test pairings only use compact subsets of A. -/
def annularAddition (u : C(annulusA, ℝ)) (z : ℂ) : ℝ :=
  if hz : z ∈ (annulusA : Set ℂ) then u ⟨z, hz⟩ else 0

theorem annularAddition_apply (u : C(annulusA, ℝ)) (z : annulusA) :
    annularAddition u z = u z := by simp [annularAddition, z.2]

end CriticalFK.S02

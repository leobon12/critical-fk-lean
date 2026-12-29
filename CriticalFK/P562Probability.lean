import CriticalFK.I01StatementsActualDensity
import CriticalFK.S13Assembly
import CriticalFK.I01StatementsChartCompiler

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P562
open I01

theorem nuisanceLaw_probability (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) :
    IsProbabilityMeasure (nuisanceLaw c P a) :=
  S13.normalizeOr_probability _ _

theorem nuisanceKernel_markov (c : FiniteChartCode) (P : ℝ) :
    IsMarkovKernel (S13.kernelOrZero (nuisanceLaw c P)) := by
  constructor
  intro a
  rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
  exact nuisanceLaw_probability c P a

/-- Normalization, including empty block families and fallback nuisance fibres. -/
theorem CompletedReferenceProbability_of :
    I01.CompletedReferenceProbability := by
  intro c _ P _
  letI : ∀ b, IsProbabilityMeasure (referenceBlockLaw c b P) := fun b => I01.D7_14_actual_of S13.reference_probability c b P
  letI := nuisanceKernel_markov c P
  change IsProbabilityMeasure (_ ⊗ₘ _) ∧ _
  exact ⟨inferInstance, Measure.fst_compProd _ _⟩

end CriticalFK.P562

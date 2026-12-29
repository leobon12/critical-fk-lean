import CriticalFK.S13DefsFiniteReference
import CriticalFK.S13DefsSelection
import CriticalFK.S13Assembly

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.S13

-- A singleton atomic mass, rather than just a type-correct measure expression.
example : atomicLaw (fun _ : Unit => (1 : ℝ≥0∞)) univ = 1 := by
  simp [atomicLaw]

-- Check the sign in the one-sided Gaussian exponent.
example : positiveCountMass 1 2 = ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ))) := by
  norm_num [positiveCountMass]

example : geometricRunMass 0 = (1 / 2 : ℝ≥0∞) := by
  norm_num [S03.geometricMass]

example : chunkMass 1 [0] = (1 / 2 : ℝ≥0∞) := by
  norm_num [chunkMass, S03.geometricMass]

example (d : ℕ) : fiberMass ({0} : Set (Fin d → ℤ)) 1 1 0 0 = 1 := by
  simp [fiberMass, gaussianWeight]

-- The normalized stages really are probability measures, including fallback.
example : (firstLaw singletonRecipe 2) univ = 1 := by
  letI : IsProbabilityMeasure (firstLaw singletonRecipe 2) :=
    normalizeOr_probability singletonRecipe.cemeteryFirst
    (atomicLaw (singletonRecipe.firstMass 2))
  exact measure_univ

example : (completionLaw singletonRecipe 2 ()) univ = 1 := by
  letI : IsProbabilityMeasure (completionLaw singletonRecipe 2 ()) :=
    normalizeOr_probability singletonRecipe.cemeteryCompletion
    (atomicLaw (singletonRecipe.completionMass 2 ()))
  exact measure_univ

example : (terminalLaw singletonRecipe ()) univ = 1 := by
  letI : IsProbabilityMeasure (terminalLaw singletonRecipe ()) :=
    normalizeOr_probability singletonRecipe.cemeteryTerminal
    (atomicLaw (singletonRecipe.terminalMass ()))
  exact measure_univ

-- The chart record has a concrete empty-block witness and no hidden theorem fields.
example : Nonempty (ChartExperiment 0 Unit Unit Unit Unit Unit Unit) :=
  ⟨{ reference := Fin.elim0
     actual := Measure.dirac ((), fun _ => ())
     parameter := Fin.elim0
     entry := Fin.elim0
     project := Fin.elim0
     treeChart := fun _ => ()
     reconstruct := fun _ => ()
     read := fun _ => ((), fun _ => ()) }⟩

end CriticalFK.S13

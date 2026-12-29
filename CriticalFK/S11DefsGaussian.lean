import CriticalFK.S11DefsProtection
import IGBlueprint.Lib.N22_1SeamWeight

noncomputable section
open Set MeasureTheory ProbabilityTheory IGBlueprint
namespace CriticalFK.S11

def collarLaw (D A B : Window) (m : ℂ → ℝ) : Measure (Fld A × Fld B) :=
  (gffLaw D m).map (fun h => (restrictField A h, restrictField B h))

/-- The observations may reach a SHARED rough Dirichlet boundary. Only
artificial changes, and the two collars from one another, have clearance.
The boundary condition is on the difference of harmonic means; it is not
an unproved Cameron–Martin energy assumption. -/
def SharedBoundaryCollars (D T A B O : Window) (m n : ℂ → ℝ) : Prop :=
  Bornology.IsBounded (points D ∪ points T) ∧
  points D ∩ points O = points T ∩ points O ∧
  points A ∪ points B ⊆ points D ∩ points T ∧
  IsCompact (closure (points A ∪ points B)) ∧
  closure (points A ∪ points B) ⊆ points O ∧
  Disjoint (closure (points A)) (closure (points B)) ∧
  Harmonic (points D) m ∧ Harmonic (points T) n ∧
  (∃ C : ℝ, ∀ z ∈ points D ∩ points T, |m z| + |n z| ≤ C) ∧
  ContinuousOn (fun z => m z - n z) (closure (points D ∩ points T) ∩ points O) ∧
  ∀ z ∈ frontier (points D) ∩ points O, m z - n z = 0

example (D A B : Window) (m : ℂ → ℝ) :
    collarLaw D A B m = (gffLaw D m).map
      (fun h => (restrictField A h, restrictField B h)) := rfl

end CriticalFK.S11

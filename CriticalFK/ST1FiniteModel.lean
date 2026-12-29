import CriticalFK.ST1Combinatorics
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace CriticalFK.ST1.FiniteModel

/-! The facts about these objects are proved in other files: the dual
map is planar (`P73.dual_planar'`), the number of loops and Euler's formula (`P73.planar_ell_euler`), invariance
under isomorphism (`P266.ell_isom`), the primal graph is connected (`P266.primal_connected`), the partition function
is positive (`P191.partitionFunction_pos`). -/

instance finiteModelMeasurable (n : ℕ+) : MeasurableSpace (F n) := ⊤
instance finiteModelSingletons (n : ℕ+) : MeasurableSingletonClass (F n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def classWeight {n : ℕ+} (x : F n) : ℕ :=
  weight (representative x).1.val (representative x).2

def partitionFunction (n : ℕ+) : ℕ := ∑ x : F n, classWeight x

def finiteModelMeasure (n : ℕ+) : Measure (F n) :=
  ((partitionFunction n : ℝ≥0∞))⁻¹ •
    ∑ x : F n, (classWeight x : ℝ≥0∞) • Measure.dirac x

end CriticalFK.ST1.FiniteModel

import CriticalFK.S09DefsMass
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S09

/-- Joint path/area transfer on a common coupling. Random areas are finite
measures with Mathlib's weak topology and evaluation sigma algebra. Their
total masses need not equal one and need not have finite expectation.
from: WeakAreaTransfer, bounded convergence, product convergence. -/
def JointAreaConvergence : Prop :=
  ∀ (Ω E Y : Type) [MeasurableSpace Ω]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (X : ℕ → Ω → E) (Z : Ω → E)
    (A : ℕ → Ω → FiniteMeasure Y) (B : Ω → FiniteMeasure Y),
    (∀ n, Measurable (X n) ∧ Measurable (A n)) →
    Measurable Z → Measurable B →
    (∀ᵐ ω ∂Q, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω)) ∧
      FiniteWeakly (fun n => (A n ω : Measure Y)) (B ω : Measure Y)) →
    FiniteWeakly (fun n => Q.map (fun ω => (X n ω, A n ω)))
      (Q.map (fun ω => (Z ω, B ω)))

/-- Finite observations determine convergence of the WHOLE countable law.
Each coordinate has its owner's Polish/Borel realization; a cemetery is a
coproduct coordinate. The zero-dimensional test retains the total mass.
This is the tightness/diagonal step after choosing a reservoir separately
for each finite observation vector.
from: finite-product tightness, countable-product compactness, uniqueness. -/
def CountableObservationTransfer : Prop :=
  ∀ (E : ℕ → Type) [∀ i, TopologicalSpace (E i)] [∀ i, PolishSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (μ : ℕ → Measure (∀ i, E i)) (ν : Measure (∀ i, E i)),
    (∀ n, IsFiniteMeasure (μ n)) → IsFiniteMeasure ν →
    (∀ d : ℕ, FiniteWeakly
      (fun n => (μ n).map (fun x => fun i : Fin d => x i.val))
      (ν.map (fun x => fun i : Fin d => x i.val))) →
    FiniteWeakly μ ν

end CriticalFK.S09

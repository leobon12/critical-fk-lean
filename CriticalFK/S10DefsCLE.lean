import CriticalFK.S10DefsLayers
import CriticalFK.S10DefsWalls
import CriticalFK.ST3CLE
import CriticalFK.S43Defs

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S10

/-- Identifies a layer's hole boundaries with occurrences in ST3's collection.
The equivalence records multiplicity; merely equality of unions would lose it.
Each loop is simple: the trace alone does not fix the loop, since a circle run twice has
the same trace, and `layerLoops` could choose it. -/
def LayerLoops (U : Window) (A : Layer) (Γ : ST3.LoopCollection) : Prop :=
  ∃ e : {n : ℕ // CellIndex U A n} ≃ ST3.Occurrence Γ,
    ∀ n, (ST3.occurrenceLoop (e n)).IsSimple ∧
      (ST3.occurrenceLoop (e n)).trace = frontier (onSphere (cell U A n))

def layerLoops (U : Window) (A : Layer) : ST3.LoopCollection :=
  Classical.epsilon (LayerLoops U A)

def IndependentFairLabels (U : Window) (c : ℝ) (P : Measure Layer) : Prop :=
  ∀ (n : ℕ) (i : Fin n → ℕ), Function.Injective i →
    ∀ B : Set Layer, MeasurableSet B →
      (∀ A A', A.trace = A'.trace → (A ∈ B ↔ A' ∈ B)) →
      (∀ A ∈ B, ∀ k, CellIndex U A (i k)) → ∀ ε : Fin n → Bool,
    P {A | A ∈ B ∧ ∀ k,
      A.label (i k) = c + (if ε k then 2 else -2) * heightGap} =
      (1 / 2 : ℝ≥0∞) ^ n * P B

/-- The free-field layer has independent fair labels and disjoint simple loop boundaries
through the two-valued-set predicates of S43. -/
def SignedDiskLaw (U : Window) (c : ℝ) : Prop :=
  S43.FairLabels U c ∧ S43.LayerIsLoops U c

example (U : Window) (A : Layer) :
    (∃ Γ, LayerLoops U A Γ) → LayerLoops U A (layerLoops U A) :=
  Classical.epsilon_spec

end CriticalFK.S10

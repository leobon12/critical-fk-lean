import CriticalFK.S09DefsComparison
import Mathlib.Topology.Instances.NNReal.Lemmas

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S09

/-- Paths and masses have a common countable node indexing. Absent paths
are `Sum.inl ()`; absent cells have mass zero. The coproduct has its usual
topology and sigma algebra. Use S08.VectorPath for the path code. -/
abbrev MassArray (P : Type*) := (List ℕ → Unit ⊕ P) × (List ℕ → ℝ≥0)

def generationView {P : Type*} (d : ℕ) (x : MassArray P) : MassArray P :=
  (fun a => if a.length < d then x.1 a else Sum.inl (),
   fun a => if a.length = d then x.2 a else 0)

def DominatesChildren {P : Type*} (x : MassArray P) : Prop :=
  ∀ a, (∑' j : ℕ, (x.2 (a ++ [j]) : ℝ≥0∞)) ≤ x.2 a

def ConservesChildren {P : Type*} (x : MassArray P) : Prop :=
  ∀ a, (∑' j : ℕ, (x.2 (a ++ [j]) : ℝ≥0∞)) = x.2 a

/-- A finite accuracy partition. The blocks are disjoint actual measurable
sets, with their mass read before any conditioning on the reservoir. -/
def SmallMassPartition {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    (ν : Measure Y) (C : ℕ → Set Y) (J : Finset ℕ) (ε η : ℝ) : Prop :=
  (∀ i ∈ J, MeasurableSet (C i) ∧ Metric.diam (C i) < ε) ∧
  Set.PairwiseDisjoint (J : Set ℕ) C ∧
  ν (⋃ i ∈ J, C i)ᶜ < ENNReal.ofReal η

example {P : Type*} (p : List ℕ → Unit ⊕ P) : ConservesChildren (p, fun _ => 0) := by
  intro a
  simp

example {P : Type*} (x : MassArray P) (a : List ℕ) : (generationView 0 x).1 a = Sum.inl () := by
  simp [generationView]

end CriticalFK.S09

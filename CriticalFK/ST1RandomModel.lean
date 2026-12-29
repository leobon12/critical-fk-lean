import CriticalFK.ST1FiniteModel
import CriticalFK.ST1Interfaces
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

noncomputable section
open Set Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.ST1
open FiniteModel

/-- The original vertex, embedded at the v corner. Choosing another dart of its
rotation cycle does not change the quotient point. -/
def vertexPoint {n : ℕ+} (σ : Rotation n) (v : Vertex σ) : FlagSphere σ :=
  flagInclusion σ (v.out, false) (triangleCorner 0)

abbrev GraphPoint := Sphere × Sphere × ℝ≥0
abbrev DistanceGraph := TopologicalSpace.NonemptyCompacts GraphPoint
instance distanceGraphMeasurable : MeasurableSpace DistanceGraph := borel DistanceGraph
instance distanceGraphBorel : BorelSpace DistanceGraph := ⟨rfl⟩

/-- The sum metric of page 4, on the product used in (1.2). -/
def graphPointDistance (p q : GraphPoint) : ℝ :=
  rho p.1 q.1 + rho p.2.1 q.2.1 + |(p.2.2 : ℝ) - q.2.2|

def hausdorffDistance (K L : DistanceGraph) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧
    (∀ p ∈ (K : Set GraphPoint), ∃ q ∈ (L : Set GraphPoint), graphPointDistance p q ≤ ε) ∧
    (∀ q ∈ (L : Set GraphPoint), ∃ p ∈ (K : Set GraphPoint), graphPointDistance p q ≤ ε)}

/-- Discrete isomorphism class plus a distinct iid area-mark triple. -/
abbrev Sample (n : ℕ+) := Σ c : F n, MarkTriple (representative c).1.val

/-- Finite mixture of the conditional product area laws. The sigma type has
its standard coproduct sigma algebra; each fiber has its product Borel algebra. -/
def sampleMeasure (n : ℕ+) : Measure (Sample n) :=
  ∑ c : F n, ((classWeight c : ℝ≥0∞) / partitionFunction n) •
    (markMeasure (representative c).1.val).map (Sigma.mk c)

/-- Actual measurable random variables, with the target algebras fixed above. -/
abbrev RandomElement (Ω E : Type) [MeasurableSpace Ω] [MeasurableSpace E] :=
  {f : Ω → E // Measurable f}

abbrev JointState := AreaMeasure × DistanceGraph × LoopCollection

/-! The facts about these objects are proved in other files: the random area
measure, distance graph, loop collection and mesh of the finite model are defined in `ST4Finite`, and
`P266.FiniteSetup_of` proves that they are well defined and measurable. -/

end CriticalFK.ST1

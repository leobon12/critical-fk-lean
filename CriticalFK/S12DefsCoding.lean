import CriticalFK.S12DefsExperiment
import CriticalFK.S08DefsLaws
import CriticalFK.S11DefsBirths
import CriticalFK.S03DefsUnits

/-! Total countable extension and owner adapters. Existence, uniqueness and
Borel reconstruction are separate proposition-valued obligations. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S12

def nodeOfBranch {D : Type} (birth : ℕ) (positive orientation : Bool)
    (source : ℝ) (area : D → ℝ≥0∞) (b : S07.Branch D)
    (labels : ℕ → Unit ⊕ ℝ) (order : ℕ → Unit ⊕ ℕ) : PrimaryNode :=
  (birth, positive, orientation, source, b.exploration.lifetime, area b.parent.disk,
    S08.vectorVersion b.exploration.lengths, labels, order)

def restartAtBirth {D E : Type} (rank : E → ℝ) (b : S11.BirthData D E) : Prop :=
  b.kind = .positive ∨ S11.inheritedTargets rank b.inherited = ∅

/-- Marginals of the SAME compatible finite exploration, not products of
independent target paths. Enumeration is fixed once, including the root. -/
def IsPrimaryExtension (enumerate : ℕ ≃ Address)
    (finite : (n : ℕ) → Measure (Fin n → Unit ⊕ PrimaryNode))
    (μ : Measure PrimaryInput) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ n,
    μ.map (fun T (i : Fin n) => T (enumerate i)) = finite n

def projectivePrimaryLaw (enumerate : ℕ ≃ Address)
    (finite : (n : ℕ) → Measure (Fin n → Unit ⊕ PrimaryNode)) : Measure PrimaryInput :=
  if h : ∃ μ, IsPrimaryExtension enumerate finite μ then h.choose else 0

/-- Pairwise formulation avoids the real-diameter junk value for unbounded
sets. On the compact realized sphere it is equivalent to vanishing mesh. -/
def UniformCellMeshExact {X : Type*} [PseudoMetricSpace X]
    (cell : Address → Set X) (remaining : Finset Address → Set Address) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : Finset Address,
    ∀ a ∈ remaining A, ∀ x ∈ cell a, ∀ y ∈ cell a, dist x y < ε

def SphereUnits {Ω X : Type*} [MeasurableSpace Ω]
    (e : PrimaryExperiment Ω X) (index : ℕ → ℕ) : Prop :=
  StrictMono index ∧ (∀ n, 2 ≤ index n) ∧
    (∀ n, e.perimeterScale n = S03.B (index n)) ∧
    ∀ n, e.triangleUnit n = 1 / (2 * (index n : ℝ))

example {D : Type} (b : S07.Branch D) (a : D → ℝ≥0∞) (i : ℕ)
    (s o : Bool) (u : ℝ) (labels order) :
    (nodeOfBranch i s o u a b labels order).1 = i := rfl
example {D E : Type} (rank : E → ℝ) (b : S11.BirthData D E) (h : b.kind = .positive) :
    restartAtBirth rank b := Or.inl h
example (e : ℕ ≃ Address) (finite : (n : ℕ) → Measure (Fin n → Unit ⊕ PrimaryNode))
    (h : ¬ ∃ μ, IsPrimaryExtension e finite μ) : projectivePrimaryLaw e finite = 0 := by
  simp [projectivePrimaryLaw, h]
example {X : Type*} [PseudoMetricSpace X] :
    UniformCellMeshExact (fun _ => (∅ : Set X)) (fun _ => Set.univ) := by
  intro ε hε
  exact ⟨∅, by simp⟩

end CriticalFK.S12

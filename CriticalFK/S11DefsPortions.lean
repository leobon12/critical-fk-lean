import IGBlueprint.Curves
import IGBlueprint.Windows
import Mathlib.MeasureTheory.Measure.Restrict

/-! S11: directed portions and target records, pp. 101–108.
We reuse the library's oriented Fréchet curve space (including its Borel
sigma algebra). Equality of portions is equality of oriented curves, not
equality of their unoriented traces. Boundary occurrences are parameters:
in applications they are the owner's prime-end/contour occurrences. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S11

abbrev DirectedPortion := IGBlueprint.Curve
abbrev HierarchyAddress := List ℕ

/-- The interval is in circular order cut at the actual source, NOT in
quantum-length fractions. Endpoints retain their boundary occurrences. -/
structure TargetInterval (E : Type*) where
  left : E
  right : E

def TargetInterval.carrier {E : Type*} (rank : E → ℝ)
    (I : TargetInterval E) : Set E := {y | rank I.left < rank y ∧ rank y < rank I.right}

/-- An empty inherited interval is distinct from a degenerate pair of ends. -/
def inheritedTargets {E : Type*} (rank : E → ℝ)
    (I : Option (TargetInterval E)) : Set E :=
  match I with | none => ∅ | some J => J.carrier rank

inductive Endpoint (E : Type*) where
  | marker (arc : DirectedPortion)
  | source (occurrence : E)
  | target (occurrence : E)

/-- `none` means no true-boundary contact. A `some` is the FIRST direction
only, and is not an independent mark attached to every later contact. -/
abbrev FirstBoundaryDirection := Option Bool

structure DirectedRecord (E : Type*) where
  initial : Endpoint E
  terminal : Endpoint E
  portion : DirectedPortion
  firstDirection : FirstBoundaryDirection

/-- A directed interior marker is a nontrivial subarc, not merely a hit point. -/
def IsInteriorMarker (D : Set Sph) (a : DirectedPortion) : Prop :=
  a.Simple ∧ a.Nontrivial ∧ a.trace ⊆ D

def Traverses (c a : DirectedPortion) (s t : ℝ) : Prop :=
  ∃ u v : ℝ, s < u ∧ u < v ∧ v < t ∧ c.part u v = a

/-- A connected time passage across a closed buffer band, in either direction. -/
def IsPassage (inner outer : Set Sph) (c : DirectedPortion) (s t : ℝ) : Prop :=
  0 ≤ s ∧ s < t ∧ t ≤ 1 ∧
  ((c.run s ∈ frontier inner ∧ c.run t ∈ frontier outer) ∨
   (c.run t ∈ frontier inner ∧ c.run s ∈ frontier outer)) ∧
  c.run '' Ioo s t ⊆ closure outer \ interior inner

/-- Joint target-valued record. The finite alternative is chosen for this
ENTIRE function, not anew for each target. Prefixes retain their rooted order. -/
structure TargetSystem (E : Type*) where
  portions : E → List (DirectedRecord E)
  commonPrefix : E → E → List (DirectedRecord E)
  anchorIntervals : ℕ → Option (TargetInterval E)
  chartOrder : E → List ℕ
  branchGrouping : E → ℕ → ℕ → Bool
  exteriorPortions : Set (List (DirectedRecord E))
  anchorPrefix : ℕ → ℕ → List (DirectedRecord E)

/-- Null endpoint exceptions are explicit. Tests and almost-everywhere
targets are both compared with the SAME joint system. -/
def SameTargetSystem {E : Type*} [MeasurableSpace E] (ν : Measure E)
    (tests : ℕ → E) (a b : TargetSystem E) : Prop :=
  (∀ n, a.portions (tests n) = b.portions (tests n) ∧
    a.chartOrder (tests n) = b.chartOrder (tests n) ∧
    a.branchGrouping (tests n) = b.branchGrouping (tests n)) ∧
  (∀ n m, a.commonPrefix (tests n) (tests m) = b.commonPrefix (tests n) (tests m)) ∧
  (∀ᵐ y ∂ν, a.portions y = b.portions y ∧ a.chartOrder y = b.chartOrder y ∧
    a.branchGrouping y = b.branchGrouping y) ∧
  (∀ᵐ y ∂ν, ∀ᵐ z ∂ν, a.commonPrefix y z = b.commonPrefix y z) ∧
  a.exteriorPortions = b.exteriorPortions ∧ a.anchorPrefix = b.anchorPrefix

/-- Actual local endpoints; exterior endpoints carry only an order/gap tag. -/
inductive IntervalEnd (E : Type*) where
  | local (occurrence : E)
  | exterior (gap : ℕ)

structure JointIntervalRecord (E : Type*) where
  endpoints : ℕ → Option (IntervalEnd E × IntervalEnd E)
  anchorOrder : E → List ℕ
  toAnchor : ℕ → List (DirectedRecord E)

example {E : Type*} (r : E → ℝ) : inheritedTargets r none = ∅ := rfl
example : (TargetInterval.mk (0 : ℝ) 1).carrier id = Ioo 0 1 := rfl
example (D : Set Sph) (a : DirectedPortion) (h : IsInteriorMarker D a) :
    a.trace ⊆ D := h.2.2
example {E : Type*} (x : E) : Endpoint.source x ≠ Endpoint.target x := by
  intro h; cases h

end CriticalFK.S11

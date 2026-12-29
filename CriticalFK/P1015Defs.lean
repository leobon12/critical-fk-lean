import CriticalFK.P801Plan
import CriticalFK.P208LocalGerms

/-! Samplewise interfaces for propagating local whole-loop agreement. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1015
open S10 P801

/-- Exactly the hypotheses of `P801.ArcPropagation`, retained on one sample. -/
structure ArcData (p : Bool) (h k : PlaneField) (S T : WallSystem)
    (O : Region) : Prop where
  isOpen : IsOpen O
  valid_left : ValidSystem p S
  valid_right : ValidSystem p T
  hierarchy_left : SphericalHierarchy h S
  hierarchy_right : SphericalHierarchy k T
  aligned : FieldAlignedOn O h k
  descendants_left : DescendantAgreement O S T
  descendants_right : DescendantAgreement O T S
  contained : SameContainedWalls O S T

/-- A point approached by children after any finite set of children is
removed. The parent itself may be the root of the tree. -/
def ChildCluster {X : Type*} [TopologicalSpace X]
    (T : P38.SeparatedDomainTree X) (a : List ℕ) (x : X) : Prop :=
  ∀ F : Finset ℕ, x ∈ closure (⋃ i ∉ F, ⋃ (_ : T.active (i :: a)), T.domain (i :: a))

/-- Two distinct parents in ONE rooted tree. The tree belongs to the
receiving system, so every nonroot boundary is an actual receiving wall. -/
def TwoParentCluster (k : PlaneField) (T : WallSystem) (x : ST3.Sphere) : Prop :=
  ∃ (V : S10.Wall) (t : Side) (D : JordanHierarchy),
    Occurs T V ∧ SideTree k T V t D ∧
    ∃ a b, D.tree.active a ∧ D.tree.active b ∧ a ≠ b ∧
      ChildCluster D.tree a x ∧ ChildCluster D.tree b x

/-- The geometry certificate allows the case in which the receiving wall
is already known directly, including a wholly contained source loop. -/
def BoundaryCertificate (k : PlaneField) (T : WallSystem) (x : ST3.Sphere) : Prop :=
  (∃ V, Occurs T V ∧ x ∈ V.loop.trace) ∨ TwoParentCluster k T x

/-- Pointwise equality of the two unions of boundary loops inside O.
This is supplied explicitly to the marking task, which needs no proof of
the finite-parent assertion in order to start. -/
def BoundaryCoverage (O : Region) (S T : WallSystem) : Prop :=
  (∀ W, Occurs S W → ∀ x ∈ W.loop.trace ∩ O,
    ∃ V, Occurs T V ∧ x ∈ V.loop.trace) ∧
  ∀ V, Occurs T V → ∀ x ∈ V.loop.trace ∩ O,
    ∃ W, Occurs S W ∧ x ∈ W.loop.trace

/-- Only marking remains once the common containing loop is known. -/
def PortionMarks (O : Region) (W V : S10.Wall) (a : Curve) : Prop :=
  W.level = V.level ∧ ∀ z ∈ a.openTrace,
    ∃ N : Region, IsOpen N ∧ z ∈ N ∧ N ⊆ O ∧ W.left ∩ N = V.left ∩ N

end CriticalFK.P1015

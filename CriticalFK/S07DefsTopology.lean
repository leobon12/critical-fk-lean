import CriticalFK.S07DefsBranch
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Convex.Hull

/-! Explicit auxiliary prime-side hull quotient for pp.57–60. The raw data
contain no Moore hypotheses. All geometric conditions are conclusions of
L5.5b (or hypotheses of separate, genuinely deterministic helper statements). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

abbrev AuxiliarySphere := OnePoint ℂ

def diameterPoint (v : CornerPath) (t : ℝ≥0) : ℂ :=
  ((2 * (t : ℝ) / v.1.toReal - 1 : ℝ) : ℂ)

def primePoint (v : CornerPath) (a : Side) (u : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * u / contourEnd v a : ℝ) * Complex.I)

structure AuxiliaryModel (v : CornerPath) where
  radius : ℕ → ℝ
  sideMap : Side → ℂ → AuxiliarySphere
  occurrence : Occurrence v → AuxiliarySphere

/-- A round disk tangent to the real-time diameter, on the indicated side. -/
def tangentCenter (v : CornerPath) (A : AuxiliaryModel v) (n : ℕ) : ℂ :=
  match jumpEnumeration v n with
  | none => 0
  | some j => diameterPoint v j.1 +
      (if j.2 = .left then 1 else -1) * (A.radius n : ℂ) * Complex.I

def tangentDisk (v : CornerPath) (A : AuxiliaryModel v) (n : ℕ) : Set ℂ :=
  if (jumpEnumeration v n).isSome then Metric.closedBall (tangentCenter v A n) (A.radius n)
  else ∅

def classHull (v : CornerPath) (u : Occurrence v) : Set ℂ :=
  convexHull ℝ {z | ∃ w : Occurrence v, DirectLink v u w ∧
    z = primePoint v w.val.1 w.val.2}

/-- A hull folds through its prime-side chart. Copies at one trunk time and
target copies are glued separately, including aperture endpoints. -/
def HullGenerator (v : CornerPath) (A : AuxiliaryModel v)
    (x y : AuxiliarySphere) : Prop :=
  (∃ u : Occurrence v, x ∈ A.sideMap u.val.1 '' classHull v u ∧
    y ∈ A.sideMap u.val.1 '' classHull v u) ∨
  ∃ u w : Occurrence v, ContactGenerator v u w ∧ A.occurrence u = x ∧ A.occurrence w = y

def auxiliarySetoid (v : CornerPath) (A : AuxiliaryModel v) : Setoid AuxiliarySphere :=
  Relation.EqvGen.setoid (HullGenerator v A)

def AuxiliaryQuotient (v : CornerPath) (A : AuxiliaryModel v) :=
  Quotient (auxiliarySetoid v A)
instance (v : CornerPath) (A : AuxiliaryModel v) : TopologicalSpace (AuxiliaryQuotient v A) :=
  inferInstanceAs (TopologicalSpace (Quotient (auxiliarySetoid v A)))

def auxiliaryProjection (v : CornerPath) (A : AuxiliaryModel v) :
    AuxiliarySphere → AuxiliaryQuotient v A := Quotient.mk _

def auxiliarySkeleton (v : CornerPath) (A : AuxiliaryModel v) : Set AuxiliarySphere :=
  {OnePoint.infty} ∪ OnePoint.some '' ((Metric.ball (0 : ℂ) 1)ᶜ ∪
    diameterPoint v '' Icc 0 v.1.toNNReal ∪ ⋃ n, tangentDisk v A n)

/-- Moore's hypotheses are listed, not hidden in an object type. -/
def MooreDecomposition (v : CornerPath) (A : AuxiliaryModel v) : Prop :=
  IsClosed {p : AuxiliarySphere × AuxiliarySphere | (auxiliarySetoid v A).r p.1 p.2} ∧
  ∀ x : AuxiliarySphere,
    let C := {y | (auxiliarySetoid v A).r x y}
    IsCompact C ∧ IsConnected C ∧ C ≠ univ ∧ IsConnected Cᶜ ∧
    (C ∩ auxiliarySkeleton v A).Nonempty

/-- Finite-large-disk form of the null-family condition, valid for an arbitrary
jump enumeration. There is no implicit local-finiteness assertion. -/
def TangentConfiguration (v : CornerPath) (A : AuxiliaryModel v) : Prop :=
  (∀ n j, jumpEnumeration v n = some j → 0 < A.radius n ∧
    tangentDisk v A n ⊆ Metric.ball (0 : ℂ) 1 ∧
    tangentDisk v A n ∩ (diameterPoint v '' Icc 0 v.1.toNNReal) = {diameterPoint v j.1}) ∧
  (∀ n m, n ≠ m → Disjoint (tangentDisk v A n) (tangentDisk v A m)) ∧
  (∀ ε > 0, {n | ε ≤ A.radius n ∧ (jumpEnumeration v n).isSome}.Finite)

def sideRegion (v : CornerPath) (A : AuxiliaryModel v) (a : Side) : Set ℂ :=
  {z | ‖z‖ < 1 ∧ (if a = .left then 0 < z.im else z.im < 0) ∧
    ∀ n, z ∉ tangentDisk v A n}

/-- The side charts uniformize the ACTUAL tangent-disk complementary regions.
The prime-circle access count is one off a tangency and two on its own side. -/
def PrimeSideAccess (v : CornerPath) (A : AuxiliaryModel v) : Prop :=
  ∀ a, (∃ e : Metric.ball (0 : ℂ) 1 ≃ₜ sideRegion v A a,
    ∀ z, A.sideMap a z.val = OnePoint.some (e z).val) ∧
    (A.sideMap a '' Metric.sphere (0 : ℂ) 1 = OnePoint.some '' frontier (sideRegion v A a)) ∧
    ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < v.1 →
      {z : ℂ | ‖z‖ = 1 ∧ A.sideMap a z = OnePoint.some (diameterPoint v t)}.encard =
        if ∃ n, jumpEnumeration v n = some (t,a) then 2 else 1

/-- The two prime circles attach to the precise occurrence labels. -/
def PrimeSideModel (v : CornerPath) (A : AuxiliaryModel v) : Prop :=
  PrimeSideAccess v A ∧
  (∀ a, ContinuousOn (A.sideMap a) (Metric.closedBall 0 1)) ∧
  (∀ u : Occurrence v, A.sideMap u.val.1 (primePoint v u.val.1 u.val.2) = A.occurrence u) ∧
  (∀ u w, (auxiliarySetoid v A).r (A.occurrence u) (A.occurrence w) ↔ Contact v u w) ∧
  (∀ a, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
    ∃ u : Occurrence v, u.val.1 = a ∧ z ∈ classHull v u)

/-- A general deterministic sphere map. Singleton REGULAR fibers are global.
Closed covering sets are retained for the zero-dimensional fiber argument. -/
def RegularFiberData (F : C(AuxiliarySphere, AuxiliarySphere))
    (R : Set AuxiliarySphere) (C : ℕ → Set AuxiliarySphere) : Prop :=
  IsOpen R ∧ Dense R ∧
  (∀ x ∈ R, F ⁻¹' {F x} = {x} ∧
    ∃ U V : Set AuxiliarySphere, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ F x ∈ V ∧
      ∃ e : U ≃ₜ V, ∀ u, (e u).val = F u.val) ∧
  (∀ n, IsClosed (C n)) ∧ Rᶜ ⊆ ⋃ n, C n ∧
  (∀ y n, IsTotallyDisconnected (C n ∩ F ⁻¹' {y}))

example (v : CornerPath) (A : AuxiliaryModel v) (x : AuxiliarySphere) :
    auxiliaryProjection v A x = auxiliaryProjection v A x := rfl

end CriticalFK.S07

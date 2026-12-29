import CriticalFK.ST1Combinatorics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic.NormNum

noncomputable section
open Set Topology MeasureTheory
open scoped ENNReal
namespace CriticalFK.ST1

abbrev Sphere := OnePoint ℂ
instance sphereMeasurable : MeasurableSpace Sphere := borel Sphere
instance sphereBorel : BorelSpace Sphere := ⟨rfl⟩

def sphereZero : Sphere := OnePoint.some 0
def sphereOne : Sphere := OnePoint.some 1
def sphereInfinity : Sphere := OnePoint.infty

def sphereValue (z : Sphere) : ℂ := z.elim 0 id
/-- Coordinate zero is the finite chart; coordinate one is the reciprocal chart. -/
def sphereCoordinate (b : Bool) (z : Sphere) : ℂ :=
  if b then z.elim 0 (fun w => w⁻¹) else sphereValue z

def sphereChartDomain (b : Bool) : Set Sphere :=
  if b then {sphereZero}ᶜ else {sphereInfinity}ᶜ

/-- Spherical holomorphy, including at infinity via the reciprocal chart. -/
def HolomorphicIntoSphere (f : ℂ → Sphere) (U : Set ℂ) : Prop :=
  ContinuousOn f U ∧ ∀ b z, z ∈ U → f z ∈ sphereChartDomain b →
    DifferentiableAt ℂ (sphereCoordinate b ∘ f) z

/-- Barycentric coordinates are (lambda_e,lambda_f); lambda_v is the remainder. -/
def triangleSet : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
abbrev Triangle := triangleSet

def barycentric (p : Triangle) : Fin 3 → ℝ :=
  ![1 - p.val.1 - p.val.2, p.val.1, p.val.2]

/-- The equilateral Euclidean realization, with side length one. -/
def triangleCoordinate (p : Triangle) : ℂ :=
  (p.val.1 : ℂ) + (p.val.2 : ℂ) * (1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I)

def triangleCorner (i : Fin 3) : Triangle :=
  if i = 0 then ⟨(0,0), by norm_num [triangleSet]⟩
  else if i = 1 then ⟨(1,0), by norm_num [triangleSet]⟩
  else ⟨(0,1), by norm_num [triangleSet]⟩

abbrev Flag (n : ℕ+) := Dart n × Bool
instance flagTopology (n : ℕ+) : TopologicalSpace (Flag n) := ⊥
instance flagDiscrete (n : ℕ+) : DiscreteTopology (Flag n) := ⟨rfl⟩

/-- Side i is opposite the corner i, with corner order (v,e,f).
The second flag bit reverses the orientation of the reference triangle. -/
def across {n : ℕ+} (σ : Rotation n) (i : Fin 3) (t : Flag n) : Flag n :=
  if i = 0 then (edgeFlip n t.1, !t.2)
  else if i = 1 then if t.2 then (σ.symm t.1, false) else (σ t.1, true)
  else (t.1, !t.2)

/-- Closed-edge identifications preserve barycentric coordinates and all
incidence occurrences, even when two corners have the same underlying label. -/
def FlagGluing {n : ℕ+} (σ : Rotation n) (x y : Flag n × Triangle) : Prop :=
  ∃ i : Fin 3, barycentric x.2 i = 0 ∧ y = (across σ i x.1, x.2)

abbrev FlagSphere {n : ℕ+} (σ : Rotation n) :=
  Quotient (Relation.EqvGen.setoid (FlagGluing σ))

instance flagSphereMeasurable {n : ℕ+} (σ : Rotation n) :
    MeasurableSpace (FlagSphere σ) := borel (FlagSphere σ)
instance flagSphereBorel {n : ℕ+} (σ : Rotation n) :
    BorelSpace (FlagSphere σ) := ⟨rfl⟩

def flagInclusion {n : ℕ+} (σ : Rotation n) (t : Flag n) (p : Triangle) : FlagSphere σ :=
  Quotient.mk _ (t, p)

def orientedCoordinate {n : ℕ+} (t : Flag n) (p : Triangle) : ℂ :=
  if t.2 then star (triangleCoordinate p) else triangleCoordinate p

/-- These are precisely the conical points of the flag triangulation, including
edge midpoints and face centers (whether or not the cone angle is 2*pi). -/
def conePoints {n : ℕ+} (σ : Rotation n) : Set (FlagSphere σ) :=
  {x | ∃ t i, x = flagInclusion σ t (triangleCorner i)}

/-- Oriented Euclidean local coordinates on the complement of the vertices.
On each triangle interior the transition is an orientation-preserving isometry.
This also specifies charts crossing glued sides. -/
structure FlatChart {n : ℕ+} (σ : Rotation n) where
  chart : OpenPartialHomeomorph (FlagSphere σ) ℂ
  regular : chart.source ⊆ (conePoints σ)ᶜ
  flat : ∀ t p, flagInclusion σ t p ∈ chart.source →
    (∀ i, 0 < barycentric p i) →
    ∃ a b : ℂ, ‖a‖ = 1 ∧ ∃ U : Set Triangle, IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, flagInclusion σ t q ∈ chart.source ∧
        chart (flagInclusion σ t q) = a * orientedCoordinate t q + b

/-- A conformal coordinate at any point, including cone vertices. The chart is
holomorphic relative to every flat chart off the finite vertex set. Thus the
vertex is filled by an actual complex chart, not by a missing puncture. -/
structure ConformalChart {n : ℕ+} (σ : Rotation n) where
  chart : OpenPartialHomeomorph (FlagSphere σ) ℂ
  compatible : ∀ c : FlatChart σ,
    DifferentiableOn ℂ (chart ∘ c.chart.symm)
      (c.chart.target ∩ c.chart.symm ⁻¹' chart.source)

/-- The intrinsic orientation is fixed by orientedCoordinate. Holomorphy on
all conformal charts includes the extended charts at the conical points. -/
def IsConformalUniformization {n : ℕ+} (σ : Rotation n)
    (φ : FlagSphere σ → Sphere) : Prop :=
  (∃ h : FlagSphere σ ≃ₜ Sphere, (h : FlagSphere σ → Sphere) = φ) ∧
  (∀ c : ConformalChart σ,
    HolomorphicIntoSphere (φ ∘ c.chart.symm) c.chart.target)

/-- Euclidean area pulled back by the equilateral realization, then normalized.
The map is an injective affine embedding onto a compact triangle. -/
def triangleArea : Measure Triangle :=
  let μ := (volume : Measure ℂ).comap triangleCoordinate
  (μ Set.univ)⁻¹ • μ

/-- Normalized Euclidean area: each of the 4n triangles has weight 1/(4n). -/
def area {n : ℕ+} (σ : Rotation n) : Measure (FlagSphere σ) :=
  (4 * (n : ℝ≥0∞))⁻¹ • ∑ t : Flag n, triangleArea.map (flagInclusion σ t)

/-- The drawing in Figure 1, before gluing. -/
def retainedInFlag {n : ℕ+} (A : Finset (Edge n)) (t : Flag n) : Set Triangle :=
  {p | (2 : ℝ) / 3 ≤ barycentric p 0 ∨
    (t.1.1 ∈ A ∧ barycentric p 2 ≤ (1 : ℝ) / 3)}

/-- The regions are glued first; their global boundary defines the interfaces. -/
def retained {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) : Set (FlagSphere σ) :=
  ⋃ t : Flag n, flagInclusion σ t '' retainedInFlag A t

def interfaceBoundary {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) :
    Set (FlagSphere σ) := frontier (retained σ A)

end CriticalFK.ST1

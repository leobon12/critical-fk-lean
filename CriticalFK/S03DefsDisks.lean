import CriticalFK.S03DefsUnits
import CriticalFK.ST1FiniteModel
import Mathlib.MeasureTheory.Measure.Sum

/-! Rooted occurrence disks are subspaces of ST1's map quotient, not a new map
implementation. The decoration records crossed edges. The root face is the face
containing the root dart. Zero perimeter is handled separately by one point. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical BigOperators
namespace CriticalFK.S03
open ST1

def faceOf {e : ℕ+} (M : PlanarMap e) (a : Dart e) : Face M.val :=
  (vertexGraph (faceRotation M.val)).connectedComponentMk a

def faceDarts {e : ℕ+} (M : PlanarMap e) (f : Face M.val) : Finset (Dart e) :=
  Finset.univ.filter (fun a => faceOf M a = f)

def faceDegree {e : ℕ+} (M : PlanarMap e) (f : Face M.val) : ℕ :=
  (faceDarts M f).card

def crossedDegree {e : ℕ+} (T : Decorated e) (f : Face T.1.val) : ℕ :=
  ((faceDarts T.1 f).filter (fun a => a.1 ∈ T.2)).card

/-- Vertex colors, transported to darts, are constant on each vertex cycle;
exactly the crossed links have different endpoint colors. True means blue. -/
def IsColoring {e : ℕ+} (T : Decorated e) (c : Dart e → Bool) : Prop :=
  (∀ a, c (T.1.val a) = c a) ∧
  ∀ a, (a.1 ∈ T.2 ↔ c a ≠ c (edgeFlip e a))

/-- Boundary color fixes the global exchange ambiguity. -/
def IsDisk {e : ℕ+} (p : ℕ) (T : Decorated e) : Prop :=
  0 < p ∧ faceDegree T.1 (faceOf T.1 (root e)) = p ∧
  crossedDegree T (faceOf T.1 (root e)) = 0 ∧
  (∀ f, f ≠ faceOf T.1 (root e) → faceDegree T.1 f = 3 ∧ crossedDegree T f = 2) ∧
  ∃ c, IsColoring T c ∧ ∀ a ∈ faceDarts T.1 (faceOf T.1 (root e)), c a = true

/-- Boundaryless colored FPL sphere, rooted at a crossed link directed blue to red. -/
def IsColoredSphere {e : ℕ+} (T : Decorated e) : Prop :=
  (∀ f, faceDegree T.1 f = 3 ∧ crossedDegree T f = 2) ∧
  ∃ c, IsColoring T c ∧ c (root e) = true ∧ c (edgeFlip e (root e)) = false

abbrev PositiveDisk (p : ℕ) := Σ e : ℕ+, {T : ST1.F e // IsDisk p (representative T)}
abbrev Disk (p : ℕ) := {u : Unit // p = 0} ⊕ PositiveDisk p
abbrev ColoredSphere := Σ e : ℕ+, {T : ST1.F e // IsColoredSphere (representative T)}

instance (p : ℕ) : MeasurableSpace (Disk p) := ⊤
instance (p : ℕ) : MeasurableSingletonClass (Disk p) := ⟨fun _ => .of_discrete⟩
instance (p : ℕ) : Countable (Disk p) := inferInstance
instance : MeasurableSpace ColoredSphere := ⊤

/-- Crossed-dart adjacency traverses a triangle or a crossed edge. -/
def loopGraph {e : ℕ+} (T : Decorated e) :
    SimpleGraph {a : Dart e // a.1 ∈ T.2} :=
  relationGraph fun a b => faceOf T.1 a.val = faceOf T.1 b.val ∨
    edgeFlip e a.val = b.val

instance {e : ℕ+} (T : Decorated e) : DecidableRel (loopGraph T).Adj :=
  inferInstanceAs (DecidableRel (relationGraph _).Adj)

abbrev TriangleLoop {e : ℕ+} (T : Decorated e) := (loopGraph T).ConnectedComponent

def loopCount {e : ℕ+} (T : Decorated e) : ℕ := Fintype.card (TriangleLoop T)

def diskVolume {p : ℕ} : Disk p → ℕ
  | .inl _ => 0
  | .inr T => Fintype.card (Face (representative T.2.val).1.val) - 1

def diskLoops {p : ℕ} : Disk p → ℕ
  | .inl _ => 0
  | .inr T => loopCount (representative T.2.val)

def sphereVolume (T : ColoredSphere) : ℕ :=
  Fintype.card (Face (representative T.2.val).1.val)
def sphereLoops (T : ColoredSphere) : ℕ := loopCount (representative T.2.val)

def pointDisk : Disk 0 := .inl ⟨(), rfl⟩

/-- Nonnegative extended sums remain meaningful before convergence is proved. -/
def diskWeight {p : ℕ} (x : ℝ) (D : Disk p) : ℝ≥0∞ :=
  2 ^ diskLoops D * ENNReal.ofReal x ^ diskVolume D

def diskPartition (p : ℕ) (x : ℝ) : ℝ≥0∞ := ∑' D : Disk p, diskWeight x D

def F (p : ℕ) (x : ℝ) : ℝ := (diskPartition p x).toReal

def diskCoefficient (p N : ℕ) : ℝ≥0∞ :=
  ∑' D : Disk p, if diskVolume D = N then (2 : ℝ≥0∞) ^ diskLoops D else 0

/-- This is a measure even at a divergent or zero partition function. The
probability assertion and point-mass formula require their separate statements. -/
def boltzmannDisk (p : ℕ) (x : ℝ) : Measure (Disk p) :=
  (diskPartition p x)⁻¹ • Measure.sum (fun D => diskWeight x D • Measure.dirac D)

def criticalDisk (p : ℕ) : Measure (Disk p) := boltzmannDisk p X

def volumeLaw (p : ℕ) : Measure ℤ :=
  (criticalDisk p).map (fun D => (diskVolume D : ℤ))

def volumeMass (p : ℕ) (j : ℤ) : ℝ := (volumeLaw p {j}).toReal

def scaledVolumeLaw (p : ℕ) (a : ℝ) : Measure ℝ :=
  (criticalDisk p).map (fun D => a * diskVolume D)

def f (p : ℕ) : ℝ := cStar ^ (-(p : ℤ)) * F p X

def gasketWeight (j : ℕ) (x : ℝ) : ℝ≥0∞ :=
  if j = 0 then 0 else 2 * ∑' l : ℕ,
    (Nat.choose (j + l - 1) l : ℝ≥0∞) * ENNReal.ofReal x ^ (j + l) * diskPartition l x

def g (j : ℕ) (x : ℝ) : ℝ := (gasketWeight j x).toReal
def gTilde (j : ℕ) : ℝ := cStar ^ j * g j X

/-- Sphere units refer to the existing ST1 finite measure, never to its
probability bundle whose proof is still a statement obligation. -/
def Z (n : ℕ) : ℝ := if hn : 0 < n then
  (ST1.FiniteModel.partitionFunction ⟨n, hn⟩ : ℝ) else 0

def normalizedZ (n : ℕ) : ℝ := X ^ (2 * n) * Z n

def diskChar (p : ℕ) (θ : ℝ) : ℂ :=
  ∫ D, Complex.exp (Complex.I * (θ * diskVolume D : ℝ)) ∂criticalDisk p

example : diskVolume pointDisk = 0 := rfl
example : diskLoops pointDisk = 0 := rfl
example (x : ℝ) : diskWeight x pointDisk = 1 := by simp [diskWeight, diskLoops, diskVolume, pointDisk]
example : IsEmpty (PositiveDisk 0) := ⟨fun D => Nat.not_lt_zero _ D.2.property.1⟩
example (p : ℕ) : Measurable (@diskVolume p) := measurable_of_countable _
example (p : ℕ) : f p = cStar ^ (-(p : ℤ)) * F p X := rfl
example (x : ℝ) : gasketWeight 0 x = 0 := by simp [gasketWeight]
example : normalizedZ 0 = 0 := by simp [normalizedZ, Z]
end CriticalFK.S03

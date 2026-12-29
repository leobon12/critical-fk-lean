import CriticalFK.S07DefsContours
import CriticalFK.S05Defs
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Topology.ContinuousMap.Compact

/-! Critical branch records. The marked cutting laws are in S07DefsCanonical.
S04 owns the disk state D and its kernels. S05 owns component, pinch-disk,
full-geometry and exploration records; those records are reused verbatim. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

abbrev ClosedDisk := Metric.closedBall (0 : ℂ) 1
abbrev ClosureMap := C(ClosedDisk, ℂ)

def toBool : Side → Bool | .left => false | .right => true

structure Branch (D : Type) where
  parent : S05.Component D
  exploration : S05.Exploration D

instance {D : Type} [MeasurableSpace D] : MeasurableSpace (Branch D) :=
  MeasurableSpace.comap (fun b => (b.parent, b.exploration)) inferInstance

def branchPath {D : Type} (b : Branch D) : CornerPath :=
  (b.exploration.lifetime, b.exploration.lengths)

lemma measurable_branchPath {D : Type} [MeasurableSpace D] :
    Measurable (@branchPath D) := by
  have hB : Measurable (fun b : Branch D => (b.parent, b.exploration)) := comap_measurable _
  have hE : Measurable (fun e : S05.Exploration D =>
      (e.geometry, e.lengths, e.lifetime, e.remaining, e.offspring)) := comap_measurable _
  have h := hE.comp hB.snd
  exact h.snd.snd.fst.prodMk h.snd.fst

/-- Matching uses the time and side of a length jump, never the child payload. -/
def jumpComponent {D : Type} (b : Branch D) (t : ℝ≥0) (a : Side) :
    Option (S05.PinchDisk D) :=
  if h : ∃ n c, b.exploration.offspring n = some c ∧ c.time = t ∧ c.side = toBool a
  then b.exploration.offspring (Nat.find h) else none

/-- Actual occurrence images from inherited parent arcs, jump charts and trunk.
The two aperture endpoints use the trunk copy; open heights use the child. The child
label is the height minus the LOWER end of the aperture: the value before a positive
jump, the value after a negative one (`S05.ApertureInheritance`). -/
def occurrenceImage {D : Type} (b : Branch D) (u : Occurrence (branchPath b)) : ℂ :=
  let v := branchPath b
  let a := u.val.1
  let r := u.val.2
  if r ≤ 1 then b.parent.point (toBool a) (contourHeight v a r)
  else if contourEnd v a ≤ r then b.parent.chart b.parent.target
  else let t := contourTime v a r
    if contourBefore v a t < r ∧ r < contourAfter v a t then
      match jumpComponent b t a with
      | none => b.exploration.geometry.trunk t
      | some c => c.image (contourHeight v a r -
          (if c.positive then sideLeft v a t else sidePath v a t))
    else b.exploration.geometry.trunk t

/-- Exact equality, simultaneously over every occurrence on a sample. -/
def ExactContacts {D : Type} (b : Branch D) : Prop :=
  ∀ u w : Occurrence (branchPath b),
    occurrenceImage b u = occurrenceImage b w ↔ Contact (branchPath b) u w

def SimpleTrunk {D : Type} (b : Branch D) : Prop :=
  ContinuousOn b.exploration.geometry.trunk
    (Icc 0 (branchPath b).1.toNNReal) ∧
  Set.InjOn b.exploration.geometry.trunk (Icc 0 (branchPath b).1.toNNReal)

/-- Source/target endpoint conventions on each individual circle. -/
def JordanJump {D : Type} (c : S05.PinchDisk D) : Prop :=
  0 < c.perimeter ∧ ContinuousOn c.image (Icc 0 c.perimeter) ∧
  c.image 0 = c.image c.perimeter ∧ Set.InjOn c.image (Ico 0 c.perimeter)

def JumpGeometry {D : Type} (b : Branch D) : Prop :=
  ∀ n c, b.exploration.offspring n = some c → JordanJump c ∧
    (c.positive = true → Disjoint (c.image '' Icc 0 c.perimeter)
      (b.parent.chart '' Metric.sphere (0 : ℂ) 1))

def emptyBranch (D : Type) (c : S05.Component D) : Branch D :=
  ⟨c, S05.emptyExploration D⟩
example (D : Type) (c : S05.Component D) : (branchPath (emptyBranch D c)).1 = 0 := rfl

end CriticalFK.S07

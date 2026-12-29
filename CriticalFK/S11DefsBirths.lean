import CriticalFK.S11DefsPortions
import CriticalFK.S07DefsBranch

/-! Birth and length readouts, pp. 107–108. Full branch, pinch disk,
contact relation, and Cauchy path remain S05/S07 objects. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S11

inductive BirthKind | positive | negative | internalReturn deriving DecidableEq

/-- A birth points back to the actual offspring record and contour occurrence.
`access` retains the prime-end occurrence; its physical image alone would not
identify the pinch. No contact theorem is a field of this record. -/
structure BirthData (D E : Type) where
  parent : S07.Branch D
  offspringIndex : ℕ
  cut : S07.Occurrence (S07.branchPath parent)
  access : E
  toCut : DirectedPortion
  kind : BirthKind
  inherited : Option (TargetInterval E)
  discoveredEarlierOutside : Bool

def BirthData.child {D E : Type} (b : BirthData D E) : Option (S05.PinchDisk D) :=
  b.parent.exploration.offspring b.offspringIndex

def BirthData.cutPoint {D E : Type} (b : BirthData D E) : ℂ :=
  S07.occurrenceImage b.parent b.cut

/-- Exact local data, suppressing the unknown exterior origin and disk payload. -/
def SameBirth {D E : Type} (b c : BirthData D E) : Prop :=
  b.access = c.access ∧ b.toCut = c.toCut ∧ b.kind = c.kind ∧
  b.inherited = c.inherited ∧ b.discoveredEarlierOutside = c.discoveredEarlierOutside ∧
  b.cutPoint = c.cutPoint ∧
  ∀ d e, b.child = some d → c.child = some e →
    d.positive = e.positive ∧ d.chart '' Metric.ball 0 1 = e.chart '' Metric.ball 0 1

inductive ArcOrigin | outer | positiveCircle (index : ℕ) deriving DecidableEq

/-- Restriction of an OWNER-SUPPLIED side measure, with the same interior side.
No opposite-side measure equality is built into this readout. -/
structure InheritedArc (E : Type*) [MeasurableSpace E] where
  origin : ArcOrigin
  side : Bool
  interval : TargetInterval E
  rank : E → ℝ
  measure : Measure E
  physical : E → Sph

def InheritedArc.length {E : Type*} [MeasurableSpace E] (a : InheritedArc E) : ℝ≥0∞ :=
  a.measure (a.interval.carrier a.rank)

def frontierLength {E : Type*} [MeasurableSpace E]
    (arcs : ℕ → Option (InheritedArc E)) : ℝ≥0∞ :=
  ∑' n, match arcs n with | none => 0 | some a => a.length

/-- `post=false` means the left limit; apertures retain both endpoint values. -/
def frontierValue (v : S07.CornerPath) (a : S07.Side) (t : ℝ≥0) (post : Bool) : ℝ :=
  if post then S07.sidePath v a t else S07.sideLeft v a t

structure InternalBlock (D E : Type) [MeasurableSpace E] where
  branch : S07.Branch D
  first : ℝ≥0
  last : ℝ≥0
  inherited : S07.Side → Bool → ℝ≥0 → ℕ → Option (InheritedArc E)
  births : ℕ → Option (BirthData D E)
  future : List ℕ → Option (S07.Branch D)

/-- Wholly retained means the DOMAIN WITH ITS FRONTIERS, not just a trunk arc. -/
def WhollyRetained {D E : Type} [MeasurableSpace E]
    (B : InternalBlock D E) (U : Set Sph) : Prop :=
  pt '' closure (B.branch.parent.chart '' Metric.ball 0 1) ⊆ U ∧
  ∀ a post t n I, t ∈ Icc B.first B.last → B.inherited a post t n = some I →
    I.physical '' I.interval.carrier I.rank ⊆ U

def blockIncrement {D E : Type} [MeasurableSpace E]
    (B : InternalBlock D E) (a : S07.Side) (u : ℝ≥0) : ℝ :=
  S07.sidePath (S07.branchPath B.branch) a (B.first + u) -
    S07.sidePath (S07.branchPath B.branch) a B.first

/-- Finitely many tagged crossing jumps may be removed. EVERY other positive
jump exceeding the cutoff is counted; the one-side normalization is 2ε. -/
def positiveJumpCount (v : S07.CornerPath) (a : S07.Side)
    (s t : ℝ≥0) (ε : ℝ) (deleted : Finset (ℝ≥0 × S07.Side)) : ℝ :=
  ({u : ℝ≥0 | u ∈ Ioc s t ∧ (u : ℝ≥0∞) < v.1 ∧
    ε < S07.sideJump v a u ∧ (u, a) ∉ deleted}.ncard : ℝ)

def bothPositiveCount (v : S07.CornerPath) (s t : ℝ≥0) (ε : ℝ)
    (deleted : Finset (ℝ≥0 × S07.Side)) : ℝ :=
  positiveJumpCount v .left s t ε deleted + positiveJumpCount v .right s t ε deleted

def UniformClock (v : S07.CornerPath) (T : ℝ≥0) : Prop :=
  ∀ deleted : Finset (ℝ≥0 × S07.Side), ∀ η > 0, ∃ δ > 0,
    ∀ ε ∈ Ioo 0 δ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T,
      (∀ a, |2 * ε * positiveJumpCount v a s t ε deleted - (t - s : ℝ≥0)| < η) ∧
      |ε * bothPositiveCount v s t ε deleted - (t - s : ℝ≥0)| < η

def elapsedClock (v : S07.CornerPath) (s t : ℝ≥0)
    (deleted : Finset (ℝ≥0 × S07.Side)) : ℝ :=
  limUnder atTop fun n : ℕ =>
    (1 / ((n : ℝ) + 1)) * bothPositiveCount v s t (1 / ((n : ℝ) + 1)) deleted

def scaledLengthPath (b : ℝ) (Z : ℝ → ℝ × ℝ) : ℝ → ℝ × ℝ :=
  fun u => b • Z (u / b)

example {E : Type*} [MeasurableSpace E] :
    frontierLength (fun _ => (none : Option (InheritedArc E))) = 0 := by
  simp [frontierLength]
example (v : S07.CornerPath) (a : S07.Side) (s : ℝ≥0) (ε : ℝ) (F) :
    positiveJumpCount v a s s ε F = 0 := by
  simp [positiveJumpCount]
example (Z : ℝ → ℝ × ℝ) : scaledLengthPath 1 Z = Z := by
  funext u; simp [scaledLengthPath]

end CriticalFK.S11

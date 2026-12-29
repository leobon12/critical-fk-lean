import CriticalFK.P550Plan

/-! P866: the vocabulary for `P550.Gap3`. A transport row follows ONE slot (its witness) from the
interface which creates it to the interface which consumes it. `AffineOn` is what a row has to be;
`SameWalk`, `SameLift` say that two realizations of a code have the same finite history. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P866
open I01

abbrev Obs := PalmSample → ℝ → MosaicMarks → ℤ
abbrev reqs (c : FiniteChartCode) : MosaicRequests := mosaicRequests c.key.requests

/-- One affine expression gives the observed integer on EVERY realization of the code. -/
def AffineOn (c : FiniteChartCode) (f : Obs) : Prop :=
  ∃ e : S12.SlotExpression c.key.schema.first.length c.key.schema.chunks,
    ∀ x P m, c.Realized x P m →
      f x P m = e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e

/-! ### The witness of a branch -/

/-- Common occurrences of two interfaces, in the order of `transportValues`. -/
def pairs (s t : List (ℕ × ℕ)) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  s.flatMap fun a => (t.filter (fun b => b.1 = a.1)).map fun b => (a, b)

def pairValue (rev : Bool) (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
  (z.2.2 : ℤ) - (if rev then -1 else 1) * (z.1.2 : ℤ)

/-- The common slots of branch number r, in the order of the source. -/
def branchPairs (s t : List (ℕ × ℕ)) (rev : Bool) (r : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  match (transportValues s t rev)[r]? with
  | some v => (pairs s t).filter fun z => pairValue rev z = v
  | none => []

/-- The slot which represents branch number r: the one at the consumer position 0 if there is one, else the one at the source
position 0, else the first one in the order of the source. -/
def witness (s t : List (ℕ × ℕ)) (rev : Bool) (r : ℕ) : Option ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let l := branchPairs s t rev r
  (l.find? fun z => z.2.2 = 0).or ((l.find? fun z => z.1.2 = 0).or l.head?)

/-- A transport or threshold row of a code. -/
structure Row where
  source : BoundaryPort
  consumer : BoundaryPort
  rev : Bool
  branch : ℕ

def Row.In (q : Row) (c : FiniteChartCode) : Prop :=
  ∃ b : Fin c.blocks, .transport q.source q.consumer q.rev q.branch ∈ c.rows[b] ∨
    .threshold q.source q.consumer q.rev q.branch ∈ c.rows[b]

section row
variable (c : FiniteChartCode) (q : Row) (x : PalmSample) (P : ℝ) (m : MosaicMarks)

def wit : (ℕ × ℕ) × (ℕ × ℕ) :=
  (witness (chartInterface x P c.key.requests m q.source)
    (chartInterface x P c.key.requests m q.consumer) q.rev q.branch).getD ((0,0),(0,0))
/-- The slot which the row follows. -/
def slot : ℕ := (wit c q x P m).1.1

/-- Interfaces number 0 (left side, outer side of a ring) run with the boundary of the disk,
interfaces number 1 (right side, inner side of a ring) run against it. -/
def sgn (k : ℕ) : ℤ := if k = 0 then 1 else -1
/-- Positions in the source and in the consumer, both in the direction of the boundary. -/
def sourcePos : ℤ := sgn q.source.2.2 * (wit c q x P m).1.2
def consumerPos : ℤ := sgn q.consumer.2.2 * (wit c q x P m).2.2
end row

/-- The direction which really holds between the two interfaces. -/
def Row.natural (q : Row) : Bool := decide (sgn q.source.2.2 * sgn q.consumer.2.2 = -1)

/-- The compiler took the real direction, or the consumer position is zero (the active slot, or a
slot of a bridge). In all other cases the integer would contain a running minimum. -/
def Directed (c : FiniteChartCode) : Prop :=
  ∀ q : Row, q.In c → q.rev = q.natural ∨
    ∀ x P m, c.Realized x P m → (wit c q x P m).2.2 = 0

/-! ### Callers -/

def rim (x : PalmSample) (a : S12.Address) : List ℕ :=
  ((mosaicCaller x a).map (·.disk.boundary)).getD []
def rimPos (x : PalmSample) (a : S12.Address) (l : ℕ) : ℤ := (rim x a).idxOf l
def sourceAt (x : PalmSample) (a : S12.Address) : ℤ :=
  ((mosaicCaller x a).map fun d => (d.sourceIndex : ℤ)).getD 0
def freshAt (x : PalmSample) (a : S12.Address) : Option Bool := (mosaicCaller x a).map (·.fresh)
def rightAt (x : PalmSample) (a : S12.Address) : List ℕ :=
  ((mosaicState x a 0).map (·.frame.right)).getD []

/-- The address of the caller which consumes the row. -/
def Row.address (q : Row) (c : FiniteChartCode) : S12.Address :=
  ((reqs c)[q.consumer.1]?.map MosaicRequest.address).getD []

/-- The caller `a` or one of its descendants has a request. -/
def Known (c : FiniteChartCode) (a : S12.Address) : Prop := ∃ r ∈ reqs c, a <+: r.address
/-- Requests which look at the route of their caller. Only these record its source. -/
def explores : MosaicRequest → Bool
  | .terminal _ .start | .central _ _ | .fresh _ => false
  | _ => true
/-- Requests with a place on the step axis of their caller. -/
def moves : MosaicRequest → Bool
  | .central _ _ | .fresh _ => false
  | _ => true
/-- A disk which is retained at its birth, before any exploration. -/
def AtBirth (c : FiniteChartCode) (i : ℕ) (a : S12.Address) : Prop :=
  (reqs c)[i]? = some (.terminal a .start)

/-- A fresh disk which is retained at its birth is read from its OWN root, not from its private
random source. -/
def StartSafe (c : FiniteChartCode) : Prop :=
  ∀ q : Row, q.In c → ∀ x P m, c.Realized x P m → ∀ a, AtBirth c q.consumer.1 a →
    freshAt x a = some true →
      chartInterface x P c.key.requests m q.consumer =
        if q.consumer.2.2 = 0 then (rim x a).zipIdx else []

/-! ### The same history -/
section pieces
variable (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ)

def piece : Option (MosaicPiece x) := (finiteMosaicPieces x P c.key.requests m)[i]?
def firstStep : ℕ := ((piece c x P m i).map (·.first)).getD 0
def lastStep : ℕ := ((piece c x P m i).map (·.last)).getD 0
def jumpEvent : Option (PeelEvent (ST1.representative x.2.1.1.1)) :=
  (piece c x P m i).bind (·.events.head?)
def sliceStart : ℕ := ((piece c x P m i).map (·.outerStart)).getD 0
/-- The disk of the caller `a` is the one cut off by the jump number i. -/
def Born (a : S12.Address) : Prop :=
  ∃ e d, jumpEvent c x P m i = some e ∧ mosaicCaller x a = some d ∧ d.disk.key = e.child.key
end pieces

/-- Order of the operations of every caller, order of the slices of every ring, sides of the jumps, mothers and freshness of the
callers agree in two samples. -/
structure SameWalk (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (x' : PalmSample) (P' : ℝ) (m' : MosaicMarks) : Prop where
  order : ∀ i i' r r', (reqs c)[i]? = some r → (reqs c)[i']? = some r' → moves r = true →
    moves r' = true → r.address = r'.address →
      (firstStep c x P m i ≤ firstStep c x P m i' ↔ firstStep c x' P' m' i ≤ firstStep c x' P' m' i')
  ring : ∀ i i' r r', (reqs c)[i]? = some r → (reqs c)[i']? = some r' → r.isChunk = true →
    r'.isChunk = true → moves r = moves r' → r.address = r'.address →
      firstStep c x P m i = firstStep c x P m i' →
      (sliceStart c x P m i ≤ sliceStart c x P m i' ↔
        sliceStart c x' P' m' i ≤ sliceStart c x' P' m' i')
  side : ∀ i r, (reqs c)[i]? = some r → r.isJump = true →
    (jumpEvent c x P m i).map (·.step.side) = (jumpEvent c x' P' m' i).map (·.step.side)
  born : ∀ i r a, (reqs c)[i]? = some r → r.isJump = true → Known c a →
    (Born c x P m i a ↔ Born c x' P' m' i a)
  fresh : ∀ a, Known c a → freshAt x a = freshAt x' a

/-- No step of a caller before one of its operations is left out. Covering the sphere does not
give this alone: a bridge without a detached disk has no triangle. -/
def Gapless (c : FiniteChartCode) : Prop :=
  ∀ x P m, c.Realized x P m → ∀ i r, (reqs c)[i]? = some r → moves r = true →
    ∀ l < firstStep c x P m i, ∃ i' r', (reqs c)[i']? = some r' ∧ moves r' = true ∧
      r'.address = r.address ∧ firstStep c x P m i' ≤ l ∧ l < lastStep c x P m i'

def Steady (c : FiniteChartCode) : Prop :=
  (∀ x P m x' P' m', c.Realized x P m → c.Realized x' P' m' → SameWalk c x P m x' P' m') ∧ Gapless c

/-- The slot of a row lies on the rims of the same callers, on the same side of source and
target, and is the first slot of its source, or of its consumer, in both samples or in none. The private source of a
fresh disk which is retained at birth is not compared. -/
structure SameLift (c : FiniteChartCode) (q : Row) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (x' : PalmSample) (P' : ℝ) (m' : MosaicMarks) : Prop where
  rim : ∀ a, a <+: q.address c → (slot c q x P m ∈ rim x a ↔ slot c q x' P' m' ∈ P866.rim x' a)
  lift : ∀ a, a <+: q.address c → slot c q x P m ∈ P866.rim x a →
    ¬ (AtBirth c q.consumer.1 a ∧ freshAt x a = some true) →
      (rimPos x a (slot c q x P m) < sourceAt x a ↔
        rimPos x' a (slot c q x' P' m') < sourceAt x' a) ∧
      (slot c q x P m ∈ rightAt x a ↔ slot c q x' P' m' ∈ rightAt x' a)
  first : (wit c q x P m).1.2 = 0 ↔ (wit c q x' P' m').1.2 = 0
  head : (((chartInterface x P c.key.requests m q.consumer).head?.map Prod.fst =
      some (slot c q x P m)) ↔
    ((chartInterface x' P' c.key.requests m' q.consumer).head?.map Prod.fst =
      some (slot c q x' P' m')))

def Lifts (c : FiniteChartCode) : Prop :=
  ∀ q : Row, q.In c → ∀ x P m x' P' m', c.Realized x P m → c.Realized x' P' m' →
    SameLift c q x P m x' P' m'

/-! ### The length ledger -/

def sideLen {x : PalmSample} (z : Option (PeelState (ST1.representative x.2.1.1.1)))
    (s : F14.Side) : ℤ := (z.map fun w => ((w.frame.sideList s).length : ℤ)).getD 0

structure Ledger (c : FiniteChartCode) : Prop where
  /-- Perimeters of the disks at birth. -/
  perimeter : ∀ a, Known c a → AffineOn c fun x _ _ => (rim x a).length
  /-- The source of a caller, if it is recorded or the attachment point. -/
  source : ∀ a, Known c a → ((∃ r ∈ reqs c, r.address = a ∧ explores r = true) ∨
    ∀ x P m, c.Realized x P m → freshAt x a = some false) → AffineOn c fun x _ _ => sourceAt x a
  /-- Change of the side lengths from the birth to an operation of the caller. -/
  before : ∀ i r s, (reqs c)[i]? = some r → moves r = true → AffineOn c fun x P m =>
    sideLen ((piece c x P m i).bind (·.before)) s - sideLen (mosaicState x r.address 0) s
  after : ∀ i r s, (reqs c)[i]? = some r → moves r = true → AffineOn c fun x P m =>
    sideLen ((piece c x P m i).bind (·.after)) s - sideLen (mosaicState x r.address 0) s

/-- For almost every sample, of random size or with exactly n edges: a property of all codes which hold from some size on. -/
def OnStable (Q : FiniteChartCode → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p →
    ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw, ∀ c : FiniteChartCode,
      (∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) → Q c

end CriticalFK.P866

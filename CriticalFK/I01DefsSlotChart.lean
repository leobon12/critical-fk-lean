import CriticalFK.I01DefsMosaics
import CriticalFK.I01DefsReference

/-! Finite semantic inputs to affine compilation. New marks are keyed at
their actual birth. Transport values are read from common physical boundary
occurrences, before any symbolic row is chosen. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.I01

abbrev BirthMark := S12.Address × ℕ

/-- The first ancestor with the inherited pool is its birth. This lookup
does not replace that pool by fresh uniforms at a target switch. -/
def poolBirth (x : PalmSample) (a : S12.Address) : S12.Address :=
  match mosaicCaller x a with
  | none => a
  | some c =>
    let j := ((List.range (a.length+1)).find? fun j =>
      ((mosaicCaller x (a.take j)).map (fun d => d.poolKey = c.poolKey)).getD false)
    a.take (j.getD a.length)

def targetPoolIndex (x : PalmSample) (a : S12.Address) : Option ℕ :=
  match mosaicCaller x a with
  | none => none
  | some c =>
    if h : ∃ j, ∃ t, c.targetAt x.2.1 j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active
    then some (Nat.find h) else none

/-- Zero names the fresh source; j+1 names the j-th uniform in that birth's
private pool. Inherited marks are therefore not extra first coordinates. -/
def callerMarkKeys (x : PalmSample) (a : S12.Address) : List BirthMark :=
  let birth := poolBirth x a
  (birth,0) :: ((targetPoolIndex x a).map (fun j => (birth,j+1))).toList

def chartMarkKeys (x : PalmSample) (h : ℕ) : List BirthMark :=
  ((mosaicRequests h).flatMap fun q => match q with
    | .terminal _ .start | .central _ _ => []
    | _ => callerMarkKeys x q.address).dedup

def birthMarkValue (x : PalmSample) (key : BirthMark) : ℤ :=
  match mosaicCaller x key.1 with
  | none => 0
  | some c => match key.2 with
    | 0 => c.sourceIndex
    | j+1 => ((c.targetAt x.2.1 j).map (fun t => c.originalRim.idxOf t)).getD 0

/-- This is syntax: the ordinary request library and the finite list of new
mark identities. The list is checked against the actual pool genealogy. -/
structure SlotChartKey where
  requests : ℕ
  marks : List BirthMark
  deriving Countable

instance : Encodable SlotChartKey := Encodable.ofCountable _

def SlotChartKey.schema (k : SlotChartKey) : S12.CoordinateSchema :=
  let old := mosaicSchema (mosaicRequests k.requests)
  ⟨(old.first.filter (fun a => match a with | .freshMark _ _ => false | _ => true)) ++
    k.marks.map (fun a => .freshMark (Encodable.encode a.1) a.2), old.chunks, old.sweeps⟩

def SlotChartKey.Valid (k : SlotChartKey) (x : PalmSample) : Prop :=
  k.marks = chartMarkKeys x k.requests

def chartKey (x : PalmSample) (h : ℕ) : SlotChartKey := ⟨h,chartMarkKeys x h⟩

def chartCoordinates (k : SlotChartKey) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    S12.SlotCoordinates k.schema where
  Y i := match k.schema.first[i] with
    | .freshMark birth j => birthMarkValue x ((Encodable.decode birth).getD [],j)
    | a => mosaicFirstValue x P k.requests m a
  e := (mosaicCoordinates x P k.requests m).e
  elapsed := (mosaicCoordinates x P k.requests m).elapsed

/-- Occurrence labels on one side of the active slot, with their distance from
it. The origin is local: no remote part of the polygon enters an index. -/
def sideLabels (b : S08.SlotFrame) (s : F14.Side) : List (ℕ × ℕ) :=
  (b.active :: (b.sideList s).reverse).zipIdx

def PeelState.freshSides {n : ℕ+} {M : ST1.Decorated n} (z : PeelState M)
    (old : List ℕ) : List (List (ℕ × ℕ)) :=
  [F14.Side.left, F14.Side.right].map fun s =>
    (sideLabels z.frame s).filter (fun a => a.1 ∉ old)

/-- Interfaces CREATED by a piece: its new slots which are still present at its
end, and the two sides of an exposed ring slice. A bridge creates no slot. -/
def MosaicPiece.outputs {x : PalmSample} (p : MosaicPiece x) : List (List (ℕ × ℕ)) :=
  match p.request with
  | .sweep _ _ _ => match p.before, p.after with
    | some z, some w => w.freshSides z.disk.boundary
    | _, _ => []
  | .face _ _ | .chunk _ _ _ _ => match p.after with
    | some w => [(p.panel.interface p.outerStart p.outerStop true).filter
          (fun a => a.1 ∈ w.disk.boundary),
        p.panel.interface p.outerStart p.outerStop false]
    | none => []
  | .central _ _ => [p.panel.interface p.outerStart p.outerStop true,
      p.panel.interface p.outerStart p.outerStop false]
  | .fresh _ | .bridge _ _ | .terminal _ _ => []

/-- The root base of a new ring is glued to the active slot. In a left ring it
has base number 0, in a right ring the last number. -/
def MosaicPiece.holdsRoot {x : PalmSample} (p : MosaicPiece x) : Prop :=
  match p.request with
  | .chunk _ _ _ _ => ∃ i : Fin p.panel.length, i.val = 0 ∧
      p.outerStart ≤ p.panel.baseIndex i ∧ p.panel.baseIndex i < p.outerStop
  | _ => True

/-- Interfaces CONSUMED by a piece. The slots which a bridge hands to its child
are not consumed by the bridge; the pieces of the child consume them. Only the
chunk at the root of a new ring consumes the active slot. -/
def MosaicPiece.inputs {x : PalmSample} (p : MosaicPiece x) : List (List (ℕ × ℕ)) :=
  match p.request with
  | .sweep _ _ _ => match p.before, p.after with
    | some z, some w => z.freshSides w.disk.boundary
    | _, _ => []
  | .bridge _ _ => match p.before, p.events.head? with
    | some z, some e => (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map
        fun l => l.map fun a => (a.1, 0)
    | _, _ => []
  | .face _ _ | .chunk _ _ _ _ => match p.before, p.events.head? with
    | some z, some e => if p.holdsRoot then
        z.freshSides (e.after.disk.boundary ++ e.child.boundary) else []
    | _, _ => []
  | .terminal _ _ => match p.after with
    | some w => if p.last = 0 ∧
          ((mosaicCaller x p.request.address).map (·.fresh)).getD false = true
        then [w.disk.boundary.zipIdx] else
        [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx,
          sideLabels w.frame .right]
    | none => []
  | .fresh _ | .central _ _ => []

/-- Piece, output/input, number of the interface inside the piece. -/
abbrev BoundaryPort := ℕ × Bool × ℕ

def chartInterface (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (q : BoundaryPort) : List (ℕ × ℕ) :=
  match (finiteMosaicPieces x P h m)[q.1]? with
  | none => []
  | some z => ((if q.2.1 then z.outputs else z.inputs)[q.2.2]?).getD []

/-- One connected index-transport branch between a creating and a consuming
interface. The occurrence key remains the physical label; equal graph vertices
are never used to match boundary copies. Both arcs lie in the closures of the
two pieces, so this integer belongs to the patch which retains both. -/
def transportValues (source consumer : List (ℕ × ℕ)) (reversed : Bool) : List ℤ :=
  (source.flatMap fun a => (consumer.filter (fun b => b.1 = a.1)).map fun b =>
    (b.2 : ℤ) - (if reversed then -1 else 1) * (a.2 : ℤ)).dedup

/-- The r-th nonempty fixed-lift branch, in source-interface order. Its
integer value comes from exact incidence. A missing branch stays explicit. -/
def chartTransport (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (source consumer : BoundaryPort) (reversed : Bool) (r : ℕ) : Option ℤ :=
  (transportValues (chartInterface x P h m source)
    (chartInterface x P h m consumer) reversed)[r]?

inductive SlotRowQuery where
  | outer (chunk : ℕ)
  | left (sweep : ℕ)
  | right (sweep : ℕ)
  | terminal (piece : ℕ)
  | transport (source consumer : BoundaryPort) (reversed : Bool) (branch : ℕ)
  | threshold (source consumer : BoundaryPort) (reversed : Bool) (branch : ℕ)
  deriving Countable

instance : Encodable SlotRowQuery := Encodable.ofCountable _

def portNumber (q : BoundaryPort) : ℕ := Nat.pair (2*q.1 + if q.2.1 then 1 else 0) q.2.2

def SlotRowQuery.kind : SlotRowQuery → S12.LocalRowKind
  | .outer j => .outerSize j
  | .left j => .sweepLeft j
  | .right j => .sweepRight j
  | .terminal j => .terminalSize j
  | .transport s c _ r => .translation (Nat.pair (portNumber s) r) (portNumber c)
  | .threshold s c _ r => .threshold (Nat.pair (portNumber s) r) (portNumber c)

/-- Independent semantic observation of the requested local integer. -/
def slotRowValue (k : SlotChartKey) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    SlotRowQuery → Option ℤ
  | .outer j => ((pieceWithChunk (finiteMosaicPieces x P k.requests m) j).map
      (fun z => (z.outerCount : ℤ)))
  | .left j => ((pieceWithSweep (finiteMosaicPieces x P k.requests m) j).map
      (fun z => z.sideChange.1))
  | .right j => ((pieceWithSweep (finiteMosaicPieces x P k.requests m) j).map
      (fun z => z.sideChange.2))
  | .terminal j => (((finiteMosaicPieces x P k.requests m)[j]?).bind
      (·.terminalDisk)).map (fun D => (D.1 : ℤ))
  | .transport s c rev r | .threshold s c rev r =>
      chartTransport x P k.requests m s c rev r

theorem chartKey_valid (x : PalmSample) (h : ℕ) : (chartKey x h).Valid x := rfl

theorem chartCoordinates_discrepancy (k : SlotChartKey) (x : PalmSample)
    (P : ℝ) (m : MosaicMarks) :
    (chartCoordinates k x P m).e = (mosaicCoordinates x P k.requests m).e := rfl

end CriticalFK.I01

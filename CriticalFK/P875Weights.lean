import CriticalFK.P553Atoms
import CriticalFK.P876Repair

/-! P875: slot weights on ONE realized sample and the counts of the first coordinates. The
definitions are those of `P877Counts.lean` (idea of P877), frozen here so that the gaps of
P875 keep their meaning. No matrix occurs. -/
noncomputable section
open Set CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P875
open I01

abbrev Weight := ℕ →₀ ℤ

/-- Total weight of a list of occurrence labels. -/
def total (l : List ℕ) : Weight →ₗ[ℤ] ℤ :=
  (l.map fun n => (Finsupp.lapply n : Weight →ₗ[ℤ] ℤ)).sum

theorem total_apply (l : List ℕ) (w : Weight) : total l w = (l.map w).sum := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have h : total (a :: l) = (Finsupp.lapply a : Weight →ₗ[ℤ] ℤ) + total l := by simp [total]
    rw [h, LinearMap.add_apply, ih]
    simp

/-- Outer or inner occurrences of the slice of a ring piece. -/
def sliceLabels {x : PalmSample} (p : MosaicPiece x) (outer : Bool) : List ℕ :=
  (p.panel.interface p.outerStart p.outerStop outer).map Prod.fst

section Sample
variable (h : ℕ) (x : PalmSample) (P : ℝ) (m : MosaicMarks)

def ringCount (outer : Bool) (j : ℕ) : Weight →ₗ[ℤ] ℤ :=
  match pieceWithChunk (finiteMosaicPieces x P h m) j with
  | none => 0
  | some p => total (sliceLabels p outer)

/-- Change of one side list along a sweep. The active and the target slot are in no list. -/
def sideCount (s : F14.Side) (j : ℕ) : Weight →ₗ[ℤ] ℤ :=
  match pieceWithSweep (finiteMosaicPieces x P h m) j with
  | none => 0
  | some p => ((p.after.map fun z => total (z.frame.sideList s)).getD 0) -
      ((p.before.map fun z => total (z.frame.sideList s)).getD 0)

/-- Occurrences in front of a source or of a target, in the rim of the birth. -/
def markCount (birth j : ℕ) : Weight →ₗ[ℤ] ℤ :=
  match mosaicCaller x ((Encodable.decode birth).getD []) with
  | none => 0
  | some c => match j with
    | 0 => total (c.disk.boundary.take c.sourceIndex)
    | j+1 => ((c.targetAt x.2.1 j).map fun t =>
        total (c.originalRim.take (c.originalRim.idxOf t))).getD 0

def bridgeCount (i : ℕ) : Weight →ₗ[ℤ] ℤ :=
  match ((finiteMosaicPieces x P h m)[i]?).bind (·.events.head?) with
  | none => 0
  | some e => match e.step with
    | .bridge _ _ => total e.child.boundary
    | .face _ _ => 0

def keyCount : S12.CoordinateKey → Weight →ₗ[ℤ] ℤ
  | .outer j => ringCount h x P m true j
  | .bridge i => bridgeCount h x P m i
  | .freshMark b j => markCount x b j
  | .sweepLeft j => sideCount h x P m .left j
  | .sweepRight j => sideCount h x P m .right j

/-- The interfaces of a piece BEFORE the occurrences of other pieces are filtered out. The index
in `chartInterface` is the position in this full list. The two slots of a bridge are point
consumers. -/
def rawPorts {x : PalmSample} (p : MosaicPiece x) (output : Bool) : List (List (ℕ × ℕ)) :=
  if output then match p.request with
    | .sweep _ _ _ => (p.after.map fun w =>
        [sideLabels w.frame .left, sideLabels w.frame .right]).getD []
    | .face _ _ | .chunk _ _ _ _ | .central _ _ =>
        [p.panel.interface p.outerStart p.outerStop true,
          p.panel.interface p.outerStart p.outerStop false]
    | _ => []
  else match p.request with
    | .sweep _ _ _ | .face _ _ | .chunk _ _ _ _ => (p.before.map fun z =>
        [sideLabels z.frame .left, sideLabels z.frame .right]).getD []
    | .terminal _ _ | .bridge _ _ => p.inputs
    | _ => []

/-- Size and side rows; transports are counted by `P875.branchCount`. -/
def queryCount : SlotRowQuery → Weight →ₗ[ℤ] ℤ
  | .outer j => ringCount h x P m true j
  | .left j => sideCount h x P m .left j
  | .right j => sideCount h x P m .right j
  | .terminal i => ((((finiteMosaicPieces x P h m)[i]?).bind (·.after)).map
      fun z => total z.disk.boundary).getD 0
  | .transport _ _ _ _ | .threshold _ _ _ _ => 0

/-- Occurrences which play a distinguished role at a measured state: active and target slots,
sources and targets of births, and slots consumed or glued by a single designated jump. -/
def Special (marks : List BirthMark) (n : ℕ) : Prop :=
  (∃ p ∈ finiteMosaicPieces x P h m, ∃ z, (p.before = some z ∨ p.after = some z) ∧
    (n = z.frame.active ∨ n = z.frame.target)) ∨
  (∃ p ∈ finiteMosaicPieces x P h m, p.request.isJump = true ∧ ∃ z, p.before = some z ∧
    ∃ e ∈ p.events, n ∈ z.disk.boundary ++ sliceLabels p true ∧
      n ∉ e.after.disk.boundary ∧ n ∉ e.child.boundary) ∨
  ∃ k ∈ marks, ∃ c, mosaicCaller x k.1 = some c ∧
    (n = c.active ∨ ∃ j, k.2 = j+1 ∧ c.targetAt x.2.1 j = some n)

/-- Chronological rank of a coordinate: the central ring, then the callers by depth, in one
caller by steps. A sweep is measured at its end, a jump at its step, a mark at the birth. -/
def birthRank : S12.CoordinateKey → ℕ ×ₗ ℕ
  | .outer j => ((pieceWithChunk (finiteMosaicPieces x P h m) j).map fun p =>
      match p.request with
      | .central _ _ => toLex (0,0)
      | _ => toLex (p.request.address.length+1, 2*p.first+1)).getD (toLex (0,0))
  | .bridge i => (((finiteMosaicPieces x P h m)[i]?).map fun p =>
      toLex (p.request.address.length+1, 2*p.first+1)).getD (toLex (0,0))
  | .freshMark b _ => toLex (((Encodable.decode (α := S12.Address) b).getD []).length+1, 0)
  | .sweepLeft j | .sweepRight j => ((pieceWithSweep (finiteMosaicPieces x P h m) j).map fun p =>
      toLex (p.request.address.length+1, 2*p.last)).getD (toLex (0,0))

end Sample

def coordinateCount (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    Weight →ₗ[ℤ] IntVec c.key.schema.first.length :=
  LinearMap.pi fun i => keyCount c.key.requests x P m c.key.schema.first[i]

end CriticalFK.P875

import CriticalFK.I01DefsRingPanels
import CriticalFK.I01DefsPrimaryExtraction

/-! The finite chart schedule and its unscaled coordinates are read from the
requested physical pieces. This is prior to symbolic projection. In particular
the coordinate reader does not define an observed integer by evaluating a row. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.I01

def MosaicRequest.isChunk : MosaicRequest → Bool
  | .central _ _ | .face _ _ | .chunk _ _ _ _ => true
  | _ => false

def MosaicRequest.isSweep : MosaicRequest → Bool
  | .sweep _ _ _ => true
  | _ => false

def chunkRank (q : MosaicRequests) (i : ℕ) : ℕ :=
  ((q.take i).filter MosaicRequest.isChunk).length

def sweepRank (q : MosaicRequests) (i : ℕ) : ℕ :=
  ((q.take i).filter MosaicRequest.isSweep).length

def requestCoordinates (q : MosaicRequests) (i : ℕ) (a : MosaicRequest) :
    List S12.CoordinateKey :=
  match a with
  | .central _ _ | .face _ _ | .chunk _ _ _ _ => [.outer (chunkRank q i)]
  | .sweep _ _ _ => [.sweepLeft (sweepRank q i), .sweepRight (sweepRank q i)]
  | .fresh b => [.freshMark (Encodable.encode b) 0]
  | .bridge _ _ => [.bridge i]
  | .terminal _ _ => []

def mosaicSchema (q : MosaicRequests) : S12.CoordinateSchema :=
  ⟨(q.zipIdx.flatMap fun (a,i) => requestCoordinates q i a),
    (q.filter MosaicRequest.isChunk).length,
    (q.filter MosaicRequest.isSweep).length⟩

def MosaicPiece.outerCount {x : PalmSample} (p : MosaicPiece x) : ℕ :=
  p.outerStop - p.outerStart

/-- Full inner bases in the selected outer-rooted runs. A central ring is
read in its selected cyclic word; face runs use their chronological order. -/
def MosaicPiece.innerCount {x : PalmSample} (p : MosaicPiece x) : ℕ :=
  match p.request with
  | .central _ _ =>
      let r := centralPanel x
      ((List.finRange r.length).filter fun i =>
        p.outerStart ≤ r.baseIndex i ∧ r.baseIndex i < p.outerStop).length - p.outerCount
  | _ => match (p.events.head?).map (·.step) with
    | some (F14.Step.face _ runs) => ((runs.drop p.outerStart).take p.outerCount).sum
    | _ => 0

def pieceWithChunk (pieces : List (MosaicPiece x)) (j : ℕ) : Option (MosaicPiece x) :=
  (pieces.filter (fun p => p.request.isChunk))[j]?

def pieceWithSweep (pieces : List (MosaicPiece x)) (j : ℕ) : Option (MosaicPiece x) :=
  (pieces.filter (fun p => p.request.isSweep))[j]?

def mosaicFirstValue (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) :
    S12.CoordinateKey → ℤ :=
  let ps := finiteMosaicPieces x P h m
  fun key => match key with
  | .outer j => ((pieceWithChunk ps j).map (·.outerCount)).getD 0
  | .bridge j => match ((ps[j]?).bind (·.events.head?)).map (·.step) with
    | some (F14.Step.bridge _ k) => k
    | _ => 0
  | .freshMark birth _ =>
      let a := (Encodable.decode (α := S12.Address) birth).getD []
      ((mosaicCaller x a).map (·.sourceIndex)).getD 0
  | .sweepLeft j => ((pieceWithSweep ps j).map (fun p => p.sideChange.1)).getD 0
  | .sweepRight j => ((pieceWithSweep ps j).map (fun p => p.sideChange.2)).getD 0

def mosaicOuter (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (j : Fin (mosaicSchema (mosaicRequests h)).chunks) : ℤ :=
  ((pieceWithChunk (finiteMosaicPieces x P h m) j).map (·.outerCount)).getD 0

def mosaicInner (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (j : Fin (mosaicSchema (mosaicRequests h)).chunks) : ℤ :=
  ((pieceWithChunk (finiteMosaicPieces x P h m) j).map (·.innerCount)).getD 0

def mosaicCoordinates (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) :
    S12.SlotCoordinates (mosaicSchema (mosaicRequests h)) where
  Y i := mosaicFirstValue x P h m ((mosaicSchema (mosaicRequests h)).first[i])
  e i := mosaicInner x P h m i - mosaicOuter x P h m i
  elapsed i := ((pieceWithSweep (finiteMosaicPieces x P h m) i).map
    (fun p => p.last-p.first)).getD 0

def MosaicPiece.polygon {x : PalmSample} (p : MosaicPiece x) : ℕ :=
  Encodable.encode p.request.address

def MosaicPiece.instruction {x : PalmSample} (P : ℝ) (m : MosaicMarks) (i : ℕ)
    (p : MosaicPiece x) : S12.MosaicInstruction :=
  match p.request with
  | .fresh a => .fresh p.polygon (Encodable.encode a) 0
      (((mosaicCaller x a).map (fun c => sourceSeed x.2.1.2 c.disk.key)).getD 0)
  | .sweep _ _ _ => .sweep p.polygon i (((p.last-p.first : ℕ) : ℝ) / F05.peelingTime P)
  | .bridge _ _ | .face _ _ => .designated p.polygon i
      (((p.events.head?).map (·.instruction)).getD (.bridge .left 0 0))
  | .chunk _ _ t u => .chunk i (mosaicTime m t) (mosaicTime m u)
  | .central t u => .chunk i (mosaicTime m t) (mosaicTime m u)
  | .terminal _ _ => .terminal p.polygon i

/-- A predecessor is an already exposed survivor or child with exactly the
same physical boundary. Address equality alone is not used as incidence. -/
def piecePredecessor {x : PalmSample} (ps : List (MosaicPiece x)) (i : ℕ) : Option ℕ :=
  ((List.range i).filter fun j =>
    match ps[j]?, ps[i]? with
    | some p, some q => match q.before with
      | none => false
      | some z => ((p.after.map (fun w => w.disk.key = z.disk.key)).getD false) ∨
          ∃ e ∈ p.events, e.child.key = z.disk.key
    | _, _ => false).getLast?

def finiteMosaic (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) : S12.Mosaic :=
  let ps := finiteMosaicPieces x P h m
  ⟨ps.zipIdx.map (fun (p,i) => p.instruction P m i), mosaicSchema (mosaicRequests h),
    piecePredecessor ps,
    (fun i => ((ps[i]?).bind (fun p => mosaicCaller x p.request.address)).map
      (callerDirection x.2.1) |>.getD false),
    fun _ => 0⟩

/-- The darts of the disks which belong to a piece. -/
def MosaicPiece.ownedDarts {x : PalmSample} (p : MosaicPiece x) :
    Set (S03.TutteSide (ST1.representative x.2.1.1.1)) :=
  match p.request with
  | .terminal _ _ => (p.after.map fun z => Set.range z.disk.dart).getD ∅
  | .sweep _ _ _ => {d | ∃ e ∈ p.events, d ∈ Set.range e.child.dart}
  | .bridge _ _ => {d | (∃ z, p.before = some z ∧ d ∈ Set.range z.disk.dart) ∧
      ∀ e ∈ p.events, d ∉ Set.range e.child.dart ∧ d ∉ Set.range e.after.disk.dart}
  | _ => ∅

/-- Distinct pieces share no whole flag triangle; their boundary incidences may meet. -/
def MosaicPiece.Apart {x : PalmSample} (p q : MosaicPiece x) : Prop :=
  ∀ t : ST1.Flag (ST4.size x.1), ¬
    (Set.range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆ p.cell ∧
     Set.range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆ q.cell)

/-- No piece lies inside of another. -/
def PiecesDisjoint (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) : Prop :=
  (finiteMosaicPieces x P h m).Pairwise (fun p q => Disjoint p.ownedDarts q.ownedDarts) ∧
  (∀ p ∈ finiteMosaicPieces x P h m, ∀ a t, p.request = .terminal a t →
    ∃ z, p.after = some z ∧ 0 < z.disk.filling.1) ∧
  (finiteMosaicPieces x P h m).Pairwise MosaicPiece.Apart

/-- The pieces cover the whole sphere: a mosaic has no forgotten region, so the
tree can be rebuilt from its pieces (L7.15). Cost-free initial validity. Exact shared-prefix normalization and fixed
wrap-case refinements are further finite chart obligations, not implicit here.
The final clause chooses one chronological name per physical caller on the finite
prefix tree: different cutoffs must not duplicate a birth or its pool coordinates. -/
def finiteMosaicAdmissible (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) : Prop :=
  marksHaveShape (mosaicRequests h) m ∧
  (∀ p ∈ finiteMosaicPieces x P h m, p.Valid P (mosaicRequests h) m) ∧
  (finiteMosaicPieces x P h m).Pairwise MosaicPiece.Separate ∧
  (⋃ p ∈ finiteMosaicPieces x P h m, p.cell) = Set.univ ∧
  (finiteMosaic x P h m).Interior ∧ (finiteMosaic x P h m).Ordered ∧
  (finiteMosaic x P h m).NoTerminalReuse ∧
  (mosaicSchema (mosaicRequests h)).first.Nodup ∧ PiecesDisjoint x P h m ∧
  (∀ r ∈ mosaicRequests h, ∀ s ∈ mosaicRequests h,
    ∀ i ≤ r.address.length, ∀ j ≤ s.address.length, ∀ c d,
      mosaicCaller x (r.address.take i) = some c →
      mosaicCaller x (s.address.take j) = some d →
      c.disk.key = d.disk.key → r.address.take i = s.address.take j)

theorem mosaic_discrepancy (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (j : Fin (mosaicSchema (mosaicRequests h)).chunks) :
    S12.innerCount (mosaicOuter x P h m j) ((mosaicCoordinates x P h m).e j) =
      mosaicInner x P h m j := by
  simp [S12.innerCount, mosaicCoordinates]

end CriticalFK.I01

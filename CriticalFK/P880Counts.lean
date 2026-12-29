import CriticalFK.P880Rows

/-! Physical occurrence counts for an inner-side variation. These definitions
read lists of boundary occurrences; they do not use the compiled matrix. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P880

def countSlot (xs : List ℕ) (s : ℕ) : ℤ := xs.count s

def chunkSlots {x : I01.PalmSample} (p : I01.MosaicPiece x)
    (outer : Bool) : List ℕ :=
  (p.panel.interface p.outerStart p.outerStop outer).map Prod.fst

def chunkCount (x : I01.PalmSample) (P : ℝ) (h : ℕ)
    (m : I01.MosaicMarks) (outer : Bool) (j s : ℕ) : ℤ :=
  ((I01.pieceWithChunk (I01.finiteMosaicPieces x P h m) j).map
    (fun p => countSlot (chunkSlots p outer) s)).getD 0

def sideCount {x : I01.PalmSample} (p : I01.MosaicPiece x)
    (side : F14.Side) (s : ℕ) : ℤ :=
  (p.after.map (fun z => countSlot (z.frame.sideList side) s)).getD 0 -
    (p.before.map (fun z => countSlot (z.frame.sideList side) s)).getD 0

def markCount (x : I01.PalmSample) (key : I01.BirthMark) (s : ℕ) : ℤ :=
  match I01.mosaicCaller x key.1 with
  | none => 0
  | some c => match key.2 with
    | 0 => countSlot (c.disk.boundary.take c.sourceIndex) s
    | j+1 => ((c.targetAt x.2.1 j).map
        (fun t => countSlot (c.originalRim.take (c.originalRim.idxOf t)) s)).getD 0

def firstCount (k : I01.SlotChartKey) (x : I01.PalmSample) (P : ℝ)
    (m : I01.MosaicMarks) (s : ℕ) : S12.CoordinateKey → ℤ
  | .outer j => chunkCount x P k.requests m true j s
  | .bridge j => (((I01.finiteMosaicPieces x P k.requests m)[j]?).bind
      (·.events.head?)).map (fun e => countSlot e.child.boundary s) |>.getD 0
  | .freshMark birth j => markCount x ((Encodable.decode birth).getD [], j) s
  | .sweepLeft j => ((I01.pieceWithSweep (I01.finiteMosaicPieces x P k.requests m) j).map
      (fun p => sideCount p .left s)).getD 0
  | .sweepRight j => ((I01.pieceWithSweep (I01.finiteMosaicPieces x P k.requests m) j).map
      (fun p => sideCount p .right s)).getD 0

def atomY (c : I01.FiniteChartCode) (x : I01.PalmSample) (P : ℝ)
    (m : I01.MosaicMarks) (s : ℕ) : IntVec c.key.schema.first.length :=
  fun i => firstCount c.key x P m s c.key.schema.first[i]

def atomE (c : I01.FiniteChartCode) (x : I01.PalmSample) (P : ℝ)
    (m : I01.MosaicMarks) (s : ℕ) : IntVec c.key.schema.chunks :=
  fun a => chunkCount x P c.key.requests m false a s -
    chunkCount x P c.key.requests m true a s

def sideBases (b : S08.SlotFrame) : List (List ℕ) :=
  [b.active :: b.left.reverse, b.active :: b.right.reverse]

/-- The unfiltered origin lists. Filtering a fresh interface retains its old
indices; therefore its prefix must be counted on this list, before filtering. -/
def portBases {x : I01.PalmSample} (p : I01.MosaicPiece x)
    (output : Bool) : List (List ℕ) :=
  if output then
    match p.request with
    | .sweep _ _ _ => (p.after.map (fun z => sideBases z.frame)).getD []
    | .central _ _ | .face _ _ | .chunk _ _ _ _ =>
        [chunkSlots p true, chunkSlots p false]
    | _ => []
  else
    match p.request with
    | .sweep _ _ _ | .face _ _ | .chunk _ _ _ _ | .bridge _ _ =>
        (p.before.map (fun z => sideBases z.frame)).getD []
    | .terminal _ _ => (p.after.map (fun z =>
        [z.frame.active :: z.frame.left.reverse ++ [z.frame.target],
          z.frame.active :: z.frame.right.reverse])).getD []
    | _ => []

def portBase (x : I01.PalmSample) (P : ℝ) (h : ℕ) (m : I01.MosaicMarks)
    (q : I01.BoundaryPort) : List ℕ :=
  (((I01.finiteMosaicPieces x P h m)[q.1]?).bind
    (fun p => (portBases p q.2.1)[q.2.2]?)).getD []

/-- All pairs of occurrences in a particular fixed-lift transport branch. -/
def branchPairs (x : I01.PalmSample) (P : ℝ) (h : ℕ) (m : I01.MosaicMarks)
    (source consumer : I01.BoundaryPort) (rev : Bool) (r : ℕ) :
    List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  match I01.chartTransport x P h m source consumer rev r with
  | none => []
  | some v => (I01.chartInterface x P h m source).flatMap fun a =>
      ((I01.chartInterface x P h m consumer).filter fun b =>
        b.1 = a.1 ∧ (b.2 : ℤ) - (if rev then -1 else 1) * (a.2 : ℤ) = v).map
          (fun b => (a,b))

def transportCount (x : I01.PalmSample) (P : ℝ) (h : ℕ) (m : I01.MosaicMarks)
    (source consumer : I01.BoundaryPort) (rev : Bool) (r s : ℕ) : ℤ :=
  match (branchPairs x P h m source consumer rev r).head? with
  | none => 0
  | some (a,b) => countSlot ((portBase x P h m consumer).take b.2) s -
      (if rev then -1 else 1) * countSlot ((portBase x P h m source).take a.2) s

def rowCount (c : I01.FiniteChartCode) (x : I01.PalmSample) (P : ℝ)
    (m : I01.MosaicMarks) (s : ℕ) : I01.SlotRowQuery → ℤ
  | .outer j => firstCount c.key x P m s (.outer j)
  | .left j => firstCount c.key x P m s (.sweepLeft j)
  | .right j => firstCount c.key x P m s (.sweepRight j)
  | .terminal j => (((I01.finiteMosaicPieces x P c.key.requests m)[j]?).bind
      (·.after)).map (fun z => countSlot z.disk.boundary s) |>.getD 0
  | .transport source consumer rev r | .threshold source consumer rev r =>
      transportCount x P c.key.requests m source consumer rev r s

def endSlots (xs : List ℕ) : List ℕ := xs.head?.toList ++ xs.getLast?.toList

def pieceEnds {x : I01.PalmSample} (p : I01.MosaicPiece x) : List ℕ :=
  ((p.before.toList ++ p.after.toList).flatMap fun z =>
    [z.frame.active, z.frame.target] ++ endSlots z.disk.boundary) ++
  ((portBases p true ++ portBases p false).flatMap endSlots)

def markEnds (x : I01.PalmSample) (key : I01.BirthMark) : List ℕ :=
  match I01.mosaicCaller x key.1 with
  | none => []
  | some c => endSlots c.disk.boundary ++ endSlots c.originalRim ++
      (c.disk.boundary[c.sourceIndex]?).toList ++
      (match key.2 with | 0 => [] | j+1 => (c.targetAt x.2.1 j).toList)

/-- Distinguished macro endpoints, with branch ends on the actual occurrence
lists. Internal steps of an ordinary sweep are deliberately not enumerated. -/
def distinguishedSlots (c : I01.FiniteChartCode) (x : I01.PalmSample) (P : ℝ)
    (m : I01.MosaicMarks) : List ℕ :=
  (I01.finiteMosaicPieces x P c.key.requests m).flatMap pieceEnds ++
  c.key.marks.flatMap (markEnds x) ++
  (I01.chartPorts c.key.requests true).flatMap fun source =>
    (I01.chartPorts c.key.requests false).flatMap fun consumer =>
      let rev := I01.transportReversed
        (I01.chartInterface x P c.key.requests m source)
        (I01.chartInterface x P c.key.requests m consumer)
      (List.range (I01.transportValues
        (I01.chartInterface x P c.key.requests m source)
        (I01.chartInterface x P c.key.requests m consumer) rev).length).flatMap
          fun r => endSlots ((branchPairs x P c.key.requests m source consumer rev r).map
            (fun ab => ab.1.1))

def RegularSlot (c : I01.FiniteChartCode) (x : I01.PalmSample) (P : ℝ)
    (m : I01.MosaicMarks) (s : ℕ) : Prop := s ∉ distinguishedSlots c x P m

/-- Discrepancy and first-coordinate contributions to a homogeneous row. -/
def rowVariation (c : I01.FiniteChartCode) (x : I01.PalmSample) (P : ℝ)
    (m : I01.MosaicMarks) (s : ℕ) (q : I01.SlotRowQuery) : ℤ :=
  (I01.compiledRow c q).compile.first (atomY c x P m s) +
    (I01.compiledRow c q).compile.discrepancy (atomE c x P m s)

theorem retained_variation (c : I01.FiniteChartCode) (hc : c.Compilable)
    (b : Fin c.blocks) (j : Fin (c.dim b))
    (hj : c.rows[b][j].isRetainedCoordinate = true)
    (x : I01.PalmSample) (P : ℝ) (m : I01.MosaicMarks) (s : ℕ) :
    rowVariation c x P m s c.rows[b][j] = rowCount c x P m s c.rows[b][j] := by
  have hk := P553.retained_key_mem c hc b _ (List.getElem_mem j.isLt) hj
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hk
  have hr := P553.retained_compiled c hc b j hj ⟨i, hi⟩ he
  simp only [rowVariation, hr, S12.SlotExpression.compile, LinearMap.proj_apply,
    LinearMap.zero_apply, add_zero, atomY]
  generalize hq : c.rows[b][j] = q at hj ⊢
  cases q <;> simp_all [I01.SlotRowQuery.isRetainedCoordinate, P553.retainedKey, rowCount]

#print axioms retained_variation

end CriticalFK.P880

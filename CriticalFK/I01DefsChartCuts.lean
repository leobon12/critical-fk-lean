import CriticalFK.I01DefsBlockSamples

/-! The cut of one marked map into chart axes, entry modes and actual
continuation trees (Lemma 7.15). All continuation trees are computed by the
SAME fan interpreter, started at the actual caller which enters the disk. For
a disk with a fresh start the mode gives only colour and direction, which are
outside data; it reveals nothing about the new source. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal NNReal
namespace CriticalFK.I01

/-- Fresh start, colour and direction, and the transmitted target labels with
their order, in the relative coordinates of the entered cycle. The active slot of
an entry which is not fresh is always slot 0 (`PeelState.pointedDisk`). -/
abbrev EntryMode := Bool × (Bool × Bool) × (ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ)

def freshMode : EntryMode := (true,(false,false),fun _ => .inl (),fun _ => .inl ())

def callerMode {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) : EntryMode :=
  if c.fresh then (true,(c.positive,callerDirection x c),freshMode.2.2) else
    let v := callerNode x c 0 1 1
    (false,(v.2.1,v.2.2.1),v.2.2.2.2.2.2.2.1,v.2.2.2.2.2.2.2.2)

/-- The actual continuation from one caller, with all paths and volumes. -/
def callerTree {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) (P unit : ℝ) : S12.PrimaryInput := fun a =>
  match descendCaller x c a with
  | none => .inl ()
  | some d => .inr (callerNode x d (Encodable.encode a) P unit)

/-- The caller which enters a terminal. A stop inside a route keeps its pool,
its remaining labels and its active occurrence, which is slot 0 of the terminal disk;
nothing is resampled there. -/
def terminalEntry (x : PalmSample) (p : MosaicPiece x) :
    Option (FanCaller (ST1.representative x.2.1.1.1)) := do
  let c ← (mosaicCaller x p.request.address)
  let D ← p.terminalCell
  if p.last = 0 ∧ c.fresh = true then some c else
    some ⟨D, c.poolKey, c.originalRim, c.eligible.filter (· ∈ D.boundary), 0, false, false⟩

def sweepEntry (x : PalmSample) (p : MosaicPiece x) (k : ℕ) :
    Option (FanCaller (ST1.representative x.2.1.1.1)) := do
  let c ← (mosaicCaller x p.request.address)
  let e ← p.events[k]?
  some (detachedCaller x.2.1 c e)

/-- Entry number i of a block, in the order of `blockDisks`. -/
def blockEntry (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ)
    (m : MosaicMarks) (i : ℕ) : Option (FanCaller (ST1.representative x.2.1.1.1)) :=
  if (blockDisks (actualBlockAtom c b x P m)).length ≤ i then none else
    let d := blockDiskAt (actualBlockAtom c b x P m) i
    if d.2.1 then do
      let s ← (compiledLayout c b).sweeps[d.2.2.1]?
      let p ← pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s
      sweepEntry x p d.2.2.2
    else do
      let t ← (compiledLayout c b).terminals[d.2.2.1]?
      let p ← (finiteMosaicPieces x P c.key.requests m)[t]?
      terminalEntry x p

/-- Entry of a piece which belongs to no block: `i` is the pair (piece, rank). Only the
disks cut off by ONE sweep are ranked by perimeter; their limits are different. The two
sides of the central ring have the same limiting perimeter, so one ranking of all
entries of the chart would not be a function of the limit (P560). -/
def nuisanceEntry (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) :
    Option (FanCaller (ST1.representative x.2.1.1.1)) := do
  let (j,k) := Nat.unpair i
  if ∃ g ∈ c.groups, j ∈ g then none else do
    let p ← (finiteMosaicPieces x P c.key.requests m)[j]?
    match p.request with
    | .terminal _ _ => if k = 0 then terminalEntry x p else none
    | .sweep _ _ _ => (((List.range p.events.length).filterMap (sweepEntry x p)).mergeSort
        (fun a b => a.disk.filling.1 ≥ b.disk.filling.1))[k]?
    | _ => none

def cutEntry (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    Option (Fin c.blocks) → ℕ → Option (FanCaller (ST1.representative x.2.1.1.1))
  | some b, i => blockEntry c b x P m i
  | none, i => nuisanceEntry c x P m i

/-- S of p.125: all first-scale coordinates over P, all sweep durations over
the peeling time, and the increment paths of ALL sweeps. -/
abbrev ChartScales := (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → S12.SidePath)

def stepWordPath (P : ℝ) (word : List S08.RawMove) : S12.SidePath :=
  GMCTilings.stepPath (Real.toNNReal (1 / F05.peelingTime P)) fun k =>
    WithLp.toLp 2 ![
      ((word.take k).map (fun z => if z.1 = .left then z.2 else 0)).sum / P,
      ((word.take k).map (fun z => if z.1 = .right then z.2 else 0)).sum / P]

def finiteScales (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ChartScales :=
  let z := chartCoordinates c.key x P m
  (fun i => if h : i < c.key.schema.first.length then (z.Y ⟨i,h⟩ : ℝ) / P else 0,
    fun i => if h : i < c.key.schema.sweeps then (z.elapsed ⟨i,h⟩ : ℝ) / F05.peelingTime P else 0,
    fun i => stepWordPath P ((actualSweep x P c.key.requests m i).map Prod.fst))

/-- S_b is read from S: the macroscopic rows, local durations, local sizes and
the local sweep paths. The chunk discrepancies have order √P and drop out. -/
def scaleParameter (c : FiniteChartCode) (b : Fin c.blocks) (s : ChartScales) : BlockParameter :=
  let row (q : SlotRowQuery) := (compiledRow c q).compile.macroscopic (fun i => s.1 i)
  let values := (List.ofFn fun i : Fin (c.dim b) => row c.rows[b][i]) ++
    ((compiledLayout c b).sweeps.map s.2.1) ++
    ((compiledLayout c b).chunks.map fun j => row (.outer j))
  (fun i => values[i]?.getD 0, fun k => match (compiledLayout c b).sweeps[k]? with
    | some i => s.2.2 i
    | none => stepWordPath 0 [])

/-- Axes, modes of the entries and their actual continuation trees. The index
`none` is the nuisance part, `some b` the retained block b. -/
abbrev ChartCut (c : FiniteChartCode) :=
  ChartScales × (Option (Fin c.blocks) → ℕ → EntryMode) ×
    (Option (Fin c.blocks) → ℕ → S12.PrimaryInput)

/-- Sign and direction at its birth of the caller which a terminal stops. -/
def terminalSign (x : PalmSample) (p : MosaicPiece x) : Option (Bool × Bool) :=
  match p.request with
  | .terminal _ _ => ((mosaicCaller x p.request.address)).map
      fun c => (c.positive,callerDirection x.2.1 c)
  | _ => none

/-- The signs of the entries which are terminals, with the indices of `cutEntry`. -/
def cutSign (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    Option (Fin c.blocks) → ℕ → Option (Bool × Bool)
  | some b, i =>
    if (blockDisks (actualBlockAtom c b x P m)).length ≤ i then none else
      let d := blockDiskAt (actualBlockAtom c b x P m) i
      if d.2.1 then none else do
        let t ← (compiledLayout c b).terminals[d.2.2.1]?
        let p ← (finiteMosaicPieces x P c.key.requests m)[t]?
        terminalSign x p
  | none, i =>
    if (∃ g ∈ c.groups, i.unpair.1 ∈ g) ∨ i.unpair.2 ≠ 0 then none else do
      let p ← (finiteMosaicPieces x P c.key.requests m)[i.unpair.1]?
      terminalSign x p

/-- The mode of an entry; only the two sign bits of a terminal are changed. -/
def signedMode (s : Option (Bool × Bool)) (e : EntryMode) : EntryMode := (e.1,s.getD e.2.1,e.2.2)


def finiteChartCut (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ChartCut c :=
  (finiteScales c x P m,
    fun b i => signedMode (cutSign c x P m b i)
      (((cutEntry c x P m b i).map (callerMode x.2.1)).getD freshMode),
    fun b i => ((cutEntry c x P m b i).map
      (fun d => callerTree x.2.1 d P (pairAreaUnit P))).getD S12.emptyPrimary)

abbrev BlockJoint (c : FiniteChartCode) :=
  S12.PrimaryInput × (Fin c.blocks → BlockParameter × BlockPayload) × ChartCut c

instance entryModeTopology : TopologicalSpace EntryMode := inferInstance
instance entryModeMeasurable : MeasurableSpace EntryMode := inferInstance
instance chartScalesTopology : TopologicalSpace ChartScales := inferInstance
instance chartScalesMeasurable : MeasurableSpace ChartScales := inferInstance
instance chartCutTopology (c : FiniteChartCode) : TopologicalSpace (ChartCut c) :=
  @instTopologicalSpaceProd _ _ inferInstance
    (@instTopologicalSpaceProd _ _ inferInstance inferInstance)
instance chartCutMeasurable (c : FiniteChartCode) : MeasurableSpace (ChartCut c) :=
  @Prod.instMeasurableSpace _ _ inferInstance
    (@Prod.instMeasurableSpace _ _ inferInstance inferInstance)
instance blockJointTopology (c : FiniteChartCode) : TopologicalSpace (BlockJoint c) :=
  @instTopologicalSpaceProd _ _ inferInstance
    (@instTopologicalSpaceProd _ _ (@Pi.topologicalSpace _ _ fun _ =>
      @instTopologicalSpaceProd _ _ inferInstance inferInstance) inferInstance)
instance blockJointMeasurable (c : FiniteChartCode) : MeasurableSpace (BlockJoint c) :=
  @Prod.instMeasurableSpace _ _ inferInstance
    (@Prod.instMeasurableSpace _ _ (@MeasurableSpace.pi _ _ fun _ =>
      @Prod.instMeasurableSpace _ _ inferInstance inferInstance) inferInstance)

/-- Tree, block readings and cut of the marked map of size number j. -/
def finiteJointAt {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (c : FiniteChartCode) (j : ℕ) (z : Ω × MosaicMarks) : BlockJoint c :=
  (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j)),
    (fun b => actualBlockPair c b (p.finite j z.1) (p.scale j) z.2 (F j c b)),
    finiteChartCut c (p.finite j z.1) (p.scale j) z.2)

def finiteChartJoint {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (c : FiniteChartCode) (bound j : ℕ) : Measure (BlockJoint c) :=
  (finiteChartMeasure p c bound j).map fun z =>
    (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j)),
      (fun b => actualBlockPair c b (p.finite j z.1) (p.scale j) z.2 (F j c b)),
      finiteChartCut c (p.finite j z.1) (p.scale j) z.2)

theorem callerMode_fresh {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) (h : c.fresh = true) :
    callerMode x c = (true,(c.positive,callerDirection x c),freshMode.2.2) := by simp [callerMode, h]

end CriticalFK.I01

import CriticalFK.I01DefsChartReadouts
import CriticalFK.I01DefsActualCharts
import CriticalFK.I01DefsActualSupport
import CriticalFK.I01DefsFieldCompanion
import CriticalFK.I01DefsOrdinaryFields
import CriticalFK.S14DefsProfiles

/-! Sections 7.4 to 7.6 on the actual maps, second part (pp. 126--137): block
extractions which remember the embedded input, the places of refined pieces, the
LOCAL SIGNATURE of a block, and the field experiments of 7.23 to 7.27.
The product rule reads one block through its local signature only. Target labels are
numbered inside the entry (`normalMode`): their numbers in the list of the caller
count remote targets too, so they differ in every exterior copy. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- The two sources of maps: random size, or exactly n(j)+1 edges at stage j. -/
inductive SurfaceKind
  | free
  | unit (n : ℕ → ℕ)

/-- X with the chart marks, and all limiting profiles in the three charts. -/
abbrev MarkedReading := (SurfaceInput × MosaicMarks) × (ReadChart → SurfaceProfiles)

section Extraction
variable {Ω : Type} [MeasurableSpace Ω]

def IsSurface : SurfaceKind → RawSurfaceData Ω → Prop
  | .free, x => IsRawChartExtraction x
  | .unit n, x => IsUnitChartExtraction n x

def markedInput (x : RawSurfaceData Ω) (z : Ω × MosaicMarks) : SurfaceInput × MosaicMarks :=
  (surfaceInput x z.1,z.2)

def markedReading (x : RawSurfaceData Ω) (T : CostUnits) (z : Ω × MosaicMarks) : MarkedReading :=
  (markedInput x z,fun g => surfaceProfiles g x T z.1)

/-- The limits of payloads and cuts are joint with the embedded input, the marks and
the limiting profiles (stable convergence). `ActualBlockLimits` has this for tree, places
and marks only; a payload unrelated to the profiles of the same ω would satisfy it. The
profiles in the chart `finite` read the area marks; blocks never do. -/
def SurfaceBlockLimits (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders)
    (L : BlockLimits Ω) : Prop :=
  ∀ c bound, ∀ A : Set MarkedReading, MeasurableSet A →
    S03.WeakLimit
      (fun j => ((finiteChartMeasure x.primary c bound j).restrict (markedReading x T ⁻¹' A)).map
        (finiteJointAt x.primary F c j))
      (((limitChartMeasure x.primary c bound).restrict (markedReading x T ⁻¹' A)).map
        (limitJointAt x.primary L c))

/-- Surfaces with their profiles and all block readings on one sequence of sizes. -/
def IsSurfaceBlocks (κ : SurfaceKind) (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders)
    (L : BlockLimits Ω) : Prop :=
  IsSurface κ x ∧ T.Positive ∧ HasSurfaceLimits x T ∧ F.Borel ∧
  ReferenceBlockLimits x.primary F L ∧ ActualBlockLimits x.primary F L ∧
  SurfaceBlockLimits x T F L

end Extraction

/-! Refined pieces of a block and their places (p.127). -/

/-- `inl (i,a)`: the caller at address a of the continuation of entry i.
`inr (k,s,t)`: the part from fraction s to fraction t of piece k of the block. -/
abbrev RefineCode := (ℕ × S12.Address) ⊕ (ℕ × ℚ × ℚ)

def refineCode (r : ℕ) : RefineCode :=
  (Encodable.decode (α := RefineCode) r).getD (.inl (0,[]))

/-- A sweep is refined in time, a chunk of a ring and a whole ring in length. -/
def MosaicPiece.part {x : PalmSample} (p : MosaicPiece x) (s t : ℚ) :
    Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val) :=
  match p.request with
  | .sweep _ _ _ =>
      let lo := ⌊(s : ℝ) * p.events.length⌋₊
      let hi := ⌊(t : ℝ) * p.events.length⌋₊
      ({ p with before := p.eventBefore lo, events := (p.events.drop lo).take (hi - lo) } :
        MosaicPiece x).cell
  | .chunk _ _ _ _ | .central _ _ =>
      let size := p.outerStop - p.outerStart
      p.panel.slice (p.outerStart + ⌊(s : ℝ) * size⌋₊) (p.outerStart + ⌊(t : ℝ) * size⌋₊)
  | .face _ _ => p.panel.slice ⌊(s : ℝ) * p.panel.outer⌋₊ ⌊(t : ℝ) * p.panel.outer⌋₊
  | _ => p.cell

/-- Piece number k of block b. -/
def blockPiece (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (k : ℕ) : Option (MosaicPiece x) := do
  let i ← (c.groups.getD b.val [])[k]?
  (finiteMosaicPieces x P c.key.requests m)[i]?

/-- A refined piece of block b. The second fraction is cut off at 1, so that a part never leaves its piece. -/
def refinedCell (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ)
    (m : MosaicMarks) : RefineCode → Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val)
  | .inl (i,a) => (((cutEntry c x P m (some b) i).bind fun d => descendCaller x.2.1 d a).map
      (·.disk.cell)).getD ∅
  | .inr (k,s,t) => ((blockPiece c b x P m k).map (·.part s (min t 1))).getD ∅

/-- All retained pieces of block b with their stars. -/
def blockRegion (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ)
    (m : MosaicMarks) : Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val) :=
  ⋃ k : ℕ, ((blockPiece c b x P m k).map (fun p => p.cell ∪ p.star)).getD ∅

section Places
variable {Ω : Type} [MeasurableSpace Ω]

/-- The finite sphere placed in the chart g of the limit sphere. -/
def gaugePlacement (g : ReadChart) (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) :
    ST1.FlagSphere (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val → ST1.Sphere :=
  fun q => gaugeMap g (x.sphere ω).1 (x.primary.placement ω j q)

/-- Which rational unions of balls each refined piece of the block meets in the limit. -/
def blockPlaces (g : ReadChart) (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks)
    (z : Ω × MosaicMarks) : ℕ → ℕ → Bool := fun r i =>
  decide (spatialUpperLimit (fun j => gaugePlacement g x z.1 j ''
    refinedCell c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (refineCode r)) ∩
      ballUnion i).Nonempty

/-- Every piece of the chart which comes near K belongs to block b. This is what
retention gives (`S12.Retention.Complete`, first clause). With the stars of its own pieces alone, a ring which separates two
pieces of the block may belong to no block, and the block would not know its run word. -/
def PiecesNear (g : ReadChart) (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks)
    (K : Set ℂ) (z : Ω × MosaicMarks) : Prop :=
  ∃ O : Set ℂ, IsOpen O ∧ K ⊆ O ∧ ∀ᶠ j in atTop, ∀ i p,
    (finiteMosaicPieces (x.primary.finite j z.1) (x.primary.scale j) c.key.requests z.2)[i]? = some p →
      (gaugePlacement g x z.1 j '' (p.cell ∪ p.star) ∩ pt '' O).Nonempty → i ∈ c.groups.getD b.val []

/-- Block b covers a neighbourhood of K: every flag which meets it lies in the
retained pieces of b, from some size on; and every piece which comes near K belongs to b. -/
def BlockProtects (g : ReadChart) (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks)
    (K : Set ℂ) (z : Ω × MosaicMarks) : Prop :=
  (∃ O : Set ℂ, IsOpen O ∧ K ⊆ O ∧ ∀ᶠ j in atTop,
    ∀ t : ST1.Flag (ST4.size (x.primary.finite j z.1).1),
      let S := Set.range
        (ST1.flagInclusion (ST1.representative (x.primary.finite j z.1).2.1.1.1).1.val t)
      (gaugePlacement g x z.1 j '' S ∩ pt '' O).Nonempty →
        S ⊆ blockRegion c b (x.primary.finite j z.1) (x.primary.scale j) z.2) ∧
  PiecesNear g x c b K z

end Places

/-! Numbering of the transmitted target labels inside one entry. -/

/-- Positions on the rim lie in [0,1). A label which has left the rim gets the position 1
in `callerNode` (index of an absent slot = length of the list), also in the limit. -/
def onRim : Unit ⊕ ℝ → Bool
  | .inl _ => false
  | .inr v => decide (v < 1)

/-- The number, in the list of the caller, of the k-th label which is still on the rim. -/
def transmitted (f : ℕ → Unit ⊕ ℝ) (k : ℕ) : Option ℕ :=
  if h : ∃ i, onRim (f i) = true ∧ ((List.range i).filter fun l => onRim (f l)).length = k
  then some h.choose else none

def relabel {α : Type} (s : ℕ → Option ℕ) (f : ℕ → Unit ⊕ α) : ℕ → Unit ⊕ α := fun k =>
  ((s k).map f).getD (.inl ())

def relabelPairs (s : ℕ → Option ℕ) (f : ℕ → Unit ⊕ ℕ) : ℕ → Unit ⊕ ℕ := fun k =>
  match s k.unpair.1, s k.unpair.2 with
  | some i, some l => f (Nat.pair i l)
  | _, _ => .inl ()

/-- A fresh entry has its own list of targets, all of them on its rim. -/
def normalMode (e : EntryMode) : EntryMode :=
  if e.1 then e else
    let s := transmitted e.2.2.1
    (e.1,e.2.1,relabel s e.2.2.1,relabelPairs s e.2.2.2)

/-- Fresh source coordinate; it is 0 exactly for the callers which continue a list. -/
def nodeSource : Unit ⊕ S12.PrimaryNode → ℝ
  | .inl _ => 0
  | .inr v => v.2.2.2.1

def relabelNode (s : ℕ → Option ℕ) (v : S12.PrimaryNode) : S12.PrimaryNode :=
  (v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2.1,v.2.2.2.2.2.2.1,
    relabel s v.2.2.2.2.2.2.2.1,relabelPairs s v.2.2.2.2.2.2.2.2)

/-- The same renumbering in all callers which use the list of the entry. -/
def normalTree (e : EntryMode) (T : S12.PrimaryInput) : S12.PrimaryInput := fun a =>
  match T a with
  | .inl u => .inl u
  | .inr v => if e.1 = false ∧ ∀ i ≤ a.length, nodeSource (T (a.take i)) = 0
      then .inr (relabelNode (transmitted e.2.2.1) v) else .inr v

/-- (S_b,I_b,G_b) of (7.2) with the labels numbered inside the entries. -/
abbrev EntryData := BlockParameter × (ℕ → EntryMode) × TreeArray

def entryData (c : FiniteChartCode) (b : Fin c.blocks) (s : ChartCut c) : EntryData :=
  (scaleParameter c b s.1,(fun i => normalMode (s.2.1 (some b) i)),
    fun i => normalTree (s.2.1 (some b) i) (s.2.2 (some b) i))

instance localChartTypeMeasurable : MeasurableSpace LocalChartType := ⊤

/-! The local type of a block, without the rest of the chart: "the effective local
reference type" of Lemma 7.12, "only its local projected type" (p. 134). The code of a
whole chart lists the addresses of all exterior pieces, and these have no bound which the
fields near K know, so it must not be in a finite list (H11, 6b). -/

/-- Kind of a request, without the address of its caller, cutoffs and times. -/
def requestKind : MosaicRequest → ℕ
  | .fresh _ => 0
  | .sweep _ _ _ => 1
  | .bridge _ _ => 2
  | .face _ _ => 3
  | .chunk _ _ _ _ => 4
  | .central _ _ => 5
  | .terminal _ _ => 6

/-- The colour of a caller below a caller of colour u: the inside of a ring has the other colour. -/
def descendBlue : Bool → S12.Address → Bool
  | u, [] => u
  | u, i :: tail => match Encodable.decode (α := Bool × ℚ × ℕ) i with
    | some (face,_,_) => descendBlue (u != face) tail
    | none => descendBlue u tail

/-- Colour of the caller at a mosaic address, read from the address alone (`descendMosaicCaller`: a face flips it, a bridge keeps it).
It is the colour of the disk (`P595.mosaic_blue`). -/
def addressBlue : S12.Address → Bool
  | [] => true
  | 0 :: tail => descendBlue false tail
  | (i+1) :: tail => descendBlue true (i :: tail)

/-- The pieces of the block, by kinds and colours, in their order. The colour: passage costs
count primal walks only, so a blue and a red disk with the same filling need not have the same lengths. -/
def blockKinds (q : LocalChartType) : List (Option (ℕ × Bool)) :=
  (q.1.groups.getD q.2.val []).map fun i =>
    ((mosaicRequests q.1.key.requests)[i]?).map fun r => (requestKind r,addressBlue r.address)

/-- A row with pieces, sweeps and chunks numbered inside the block. -/
def localRow (q : LocalChartType) : SlotRowQuery → SlotRowQuery
  | .outer j => .outer (((compiledLayout q.1 q.2).chunks.map (·.val)).idxOf j)
  | .left j => .left ((compiledLayout q.1 q.2).sweeps.idxOf j)
  | .right j => .right ((compiledLayout q.1 q.2).sweeps.idxOf j)
  | .terminal i => .terminal ((q.1.groups.getD q.2.val []).idxOf i)
  | .transport s t rev k => .transport ((q.1.groups.getD q.2.val []).idxOf s.1,s.2)
      ((q.1.groups.getD q.2.val []).idxOf t.1,t.2) rev k
  | .threshold s t rev k => .threshold ((q.1.groups.getD q.2.val []).idxOf s.1,s.2)
      ((q.1.groups.getD q.2.val []).idxOf t.1,t.2) rev k

/-! The WIRING of a block: on which side of its caller a ring was found, which piece is older, which slice of
a ring follows which, which piece explores the disk cut off by which, and in which interface the ends of an interface lie. The raw block lists the inner lengths of
a ring from the active edge of its step; in the cyclic order of the sphere this is the list for a left step and the reversed list for a right step
(`runWord`), and neither the raw block, nor kinds and rows, nor the entries, nor the places say which. -/
namespace Wiring

/-- The piece is a ring, a slice of a ring, or a bridge, and was found on the right side of its caller. -/
def FoundRight {x : PalmSample} (p : MosaicPiece x) : Prop :=
  match p.request with
  | .bridge _ _ | .face _ _ | .chunk _ _ _ _ => ∃ e ∈ p.events, e.step.side = .right
  | _ => False

/-- p is older than q: it belongs to a caller above, or to the same caller and an earlier step. -/
def Older {x : PalmSample} (p q : MosaicPiece x) : Prop :=
  p.request.address <+: q.request.address ∧ (p.request.address = q.request.address → p.first < q.first)

/-- p and q are slices of one ring and q begins where p ends. -/
def Joined {x : PalmSample} (p q : MosaicPiece x) : Prop :=
  p.request.isChunk = true ∧ q.request.isChunk = true ∧ p.request.address = q.request.address ∧ p.first = q.first ∧
    p.last = q.last ∧ (p.outerStop = q.outerStart ∨ (p.outerStop = p.panel.outer ∧ q.outerStart = 0))

/-- q belongs to the caller which explores the disk cut off by p. -/
def Born {x : PalmSample} (p q : MosaicPiece x) : Prop :=
  ∃ e ∈ p.events, ∃ d, mosaicCaller x q.request.address = some d ∧ d.disk.key = e.child.key

/-- What holds between two pieces at one sample. -/
def link {x : PalmSample} (p q : MosaicPiece x) : Bool × Bool × Bool × Bool :=
  (decide (FoundRight p),decide (Older p q),decide (Joined p q),decide (Born p q))

/-- What holds between the pieces i and j at one sample. -/
def linkAt (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i j : ℕ) : Bool × Bool × Bool × Bool :=
  match (finiteMosaicPieces x P c.key.requests m)[i]?, (finiteMosaicPieces x P c.key.requests m)[j]? with
  | some p, some q => link p q
  | _, _ => (false,false,false,false)

/-- All tables of links between the pieces of a block, over all realizations of the code. For a normal code there is at most one table
(`K16.table_one`); if a code leaves something open, then the type says so. -/
def tables (q : LocalChartType) : Set (List (List (Bool × Bool × Bool × Bool))) :=
  {M | ∃ x P m, q.1.Realized x P m ∧ M = (q.1.groups.getD q.2.val []).map fun i =>
    (q.1.groups.getD q.2.val []).map fun j => linkAt q.1 x P m i j}

/-- The place of an interface in the list `FiniteChartCode.ports`. -/
def portPlace (c : FiniteChartCode) (q : BoundaryPort) : ℕ :=
  (chartPorts c.key.requests true ++ chartPorts c.key.requests false).idxOf q

/-- The first (`last = false`) or the last label of the interface p lies in the interface q. Read from the code. -/
def endIn (c : FiniteChartCode) (last : Bool) (p q : BoundaryPort) : Bool :=
  let v := c.ports.getD (portPlace c p) []
  let w := c.ports.getD (portPlace c q) []
  decide (∃ (k n : ℕ), v[k]? = some (some n) ∧ (∃ n' : ℕ, w[k]? = some (some n')) ∧
    if last then ∀ k' n' : ℕ, v[k']? = some (some n') → n' ≤ n else n = 0)

/-- In which interfaces of the piece j the ends of the interfaces of the piece i lie. -/
def ends (c : FiniteChartCode) (i j : ℕ) : List Bool :=
  [false,true].flatMap fun o => [0,1].flatMap fun y => [0,1].flatMap fun y' => [false,true].map fun last =>
    endIn c last (i,o,y) (j,!o,y')

end Wiring

/-- The wiring of a block. -/
def blockWiring (q : LocalChartType) : Set (List (List (Bool × Bool × Bool × Bool))) × List (List (List Bool)) :=
  (Wiring.tables q,(q.1.groups.getD q.2.val []).map fun i => (q.1.groups.getD q.2.val []).map fun j => Wiring.ends q.1 i j)

/-- Same wiring, same pieces, same rows, same lattice and residue class, so the same reference sampler. -/
def SameLocal (q q' : LocalChartType) : Prop :=
  blockWiring q = blockWiring q' ∧
  blockKinds q = blockKinds q' ∧
  (q.1.rows[q.2]).map (localRow q) = (q'.1.rows[q'.2]).map (localRow q') ∧
  (compiledLayout q.1 q.2).sweeps.length = (compiledLayout q'.1 q'.2).sweeps.length ∧
  (compiledLayout q.1 q.2).chunks.length = (compiledLayout q'.1 q'.2).chunks.length ∧
  (compiledLayout q.1 q.2).terminals.length = (compiledLayout q'.1 q'.2).terminals.length ∧
  HEq (chartReferenceRecipe q.1 q.2) (chartReferenceRecipe q'.1 q'.2)

/-- Number of the local type: the least code of a pair (chart, block) of this type. -/
def localNumber (q : LocalChartType) : ℕ :=
  sInf {n | ∃ q', Encodable.encode q' = n ∧ SameLocal q q'}

/-- Everything which the kernel of one block reads (pp.123, 127, 129--134): number of the
local type, values and entries, places of the refined pieces. -/
abbrev LocalSignature := ℕ × EntryData × (ℕ → ℕ → Bool)

def localSignature {Ω : Type} [MeasurableSpace Ω] (g : ReadChart) (x : RawSurfaceData Ω)
    (L : BlockLimits Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) :
    LocalSignature :=
  (localNumber ⟨c,b⟩,entryData c b (L.cut c z),blockPlaces g x c b z)

/-! Profiles and fields. -/

/-- Lower and upper passage profile, lower and upper length profile of every test. -/
abbrev LocalProfiles := ℕ → (ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞)

/-- Only tests supported in K; the others become the empty test. -/
def restrictProfiles (K : Set ℂ) (v : SurfaceProfiles) : SurfaceProfiles :=
  fun a q => v a (supportCoordinate K q)

/-- X with the auxiliary field and its walls. -/
abbrev FieldInput := SurfaceInput × S10.WallSample

/-- State and loops in the chart g. In the chart `marks` the three marks are at 0,1,∞. -/
def gaugeTarget (g : ReadChart) (s : S09.SphereSample) : ST2.State × ST3.LoopCollection :=
  if g = .marks then (ST2.resampledState s.1.1 s.2,
    ST3.mapCollection (S16.prescribedNormalization s.2) s.1.2) else s.1

/-- Real field with its actual height, and auxiliary field, in the chart g. -/
def inputFields (g : ReadChart) (v : FieldInput) : PlaneField × S10.AuxiliaryField :=
  (shift (ST2.localField 2 (gaugeTarget g v.1.2.1.1.1).1.1) v.1.2.1.2,v.2.1)

/-- The central loop in the chart g. -/
def gaugeLoop (g : ReadChart) (s : S09.SphereMarked) : ST3.Loop := s.2.1.map (gaugeMap g s.1)

/-- The first mark lies on the blue side of the central loop (`markBlue`): an event of the embedded input. -/
def blueMark (v : SurfaceInput) : Prop := markBlue v.2.1.1

/-- The sample with the colours of the map (`paintSample` in the chart g). -/
def colouredSample (g : ReadChart) (v : SurfaceInput) (w : S10.WallSample) : S10.WallSample :=
  if wallBlue (gaugeLoop g v.2.1.1) (gaugeMap g v.2.1.1.1 (v.2.1.1.1.2 0)) w ↔ blueMark v then w else flipSample w

section Fields
variable {Ω : Type} [MeasurableSpace Ω]

/-- The auxiliary field drawn given state and loops alone; its colours are not yet those of the map. -/
def plainSurfaceLaw (g : ReadChart) (x : RawSurfaceData Ω) : Measure (Ω × S10.WallSample) :=
  x.primary.law.bind fun ω =>
    (fieldCompanionKernel (gaugeTarget g (x.sphere ω).1)).map (Prod.mk ω)

/-- The auxiliary field is drawn given state and loops; it cannot read the finite maps, except for the
colours: "a blue-side field mean is 0 modulo 4 in height-gap units" (p.142; Lemma 8.6: "signed colored O data"). -/
def surfaceLaw (g : ReadChart) (x : RawSurfaceData Ω) : Measure (Ω × S10.WallSample) :=
  (plainSurfaceLaw g x).map fun s => (s.1,colouredSample g (surfaceInput x s.1) s.2)

def fieldInput (x : RawSurfaceData Ω) (s : Ω × S10.WallSample) : FieldInput :=
  (surfaceInput x s.1,s.2)

def fieldInputLaw (g : ReadChart) (x : RawSurfaceData Ω) : Measure FieldInput :=
  (surfaceLaw g x).map (fieldInput x)

/-- 7.24 on the actual maps: coordinate a is the family of ALL tests in K with cost
unit a. The local data are both fields on U, with the actual height. -/
def profileExperiment (g : ReadChart) (x : RawSurfaceData Ω) (T : CostUnits) (K : Set ℂ)
    (U : Window) : S14.ProfileExperiment FieldInput (S15.LocalPair U) ℕ (fun _ => LocalProfiles) where
  joint := (surfaceLaw g x).map fun s =>
    (fieldInput x s,restrictProfiles K (surfaceProfiles g x T s.1))
  localData := S16.localFields U ∘ inputFields g
  fullInputSigma := inferInstance

/-- Private source pools for n patches (7.22): drawn from the full input, hence neutral
for the profiles; uniform, independent of each other and of both fields on the WHOLE plane.
Independence of the fields on the patch only would allow a pool which encodes the exterior,
and 7.24 would be empty (H11, 6a). A pool may know sources and targets of the tree. -/
def IsSourcePools (g : ReadChart) (x : RawSurfaceData Ω) {n : ℕ}
    (κ : Kernel FieldInput (Fin n → Seeds)) : Prop :=
  IsMarkovKernel κ ∧
  ((fieldInputLaw g x) ⊗ₘ κ).map (fun v => (inputFields g v.1,v.2)) =
    ((fieldInputLaw g x).map (inputFields g)).prod (Measure.pi fun _ => seedsLaw)

/-- The pool of one patch. -/
def patchPool {n : ℕ} (κ : Kernel FieldInput (Fin n → Seeds)) (i : Fin n) :
    Kernel FieldInput Seeds := κ.map fun p => p i

/-- Compact sets in disjoint windows, each of which leaves room for a change of the field. -/
def IsPatches {n : ℕ} (K : Fin n → Set ℂ) (U : Fin n → Window) : Prop :=
  (∀ i, IsCompact (K i) ∧ K i ⊆ (U i : Set ℂ) ∧
    ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧ Disjoint V (U i : Set ℂ)) ∧
  Pairwise fun i l => Disjoint (U i : Set ℂ) (U l : Set ℂ)

/-- The same experiment with a pool. The pool seeds are not in `fullInputSigma`. -/
def pooledExperiment (g : ReadChart) (x : RawSurfaceData Ω) (T : CostUnits) (K : Set ℂ)
    (U : Window) (κ : Kernel FieldInput Seeds) :
    S14.ProfileExperiment (FieldInput × Seeds) (S15.LocalPair U × Seeds) ℕ
      (fun _ => LocalProfiles) where
  joint := (surfaceLaw g x).bind fun s => (κ (fieldInput x s)).map fun p =>
    ((fieldInput x s,p),restrictProfiles K (surfaceProfiles g x T s.1))
  localData v := (S16.localFields U (inputFields g v.1),v.2)
  fullInputSigma := MeasurableSpace.comap Prod.fst inferInstance

end Fields

theorem gaugeTarget_sphere (s : S09.SphereSample) : gaugeTarget .sphere s = s.1 := by
  simp [gaugeTarget]

theorem normalMode_fresh (e : EntryMode) (h : e.1 = true) : normalMode e = e := by
  simp [normalMode, h]

/-- An entry of a fresh caller is not changed at all. -/
theorem normalTree_fresh (e : EntryMode) (h : e.1 = true) (T : S12.PrimaryInput) :
    normalTree e T = T := by
  funext a
  unfold normalTree
  cases T a <;> simp [h]

end CriticalFK.I01

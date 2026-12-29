import CriticalFK.P1300Repair
import CriticalFK.P1118Repair
import CriticalFK.P1115
import CriticalFK.I01StatementsActualDensity

/-! P1300. The definitions of `I01` between a piece of the mosaic and the raw key, with the
interface reader, the owned darts and the extra clause of `Separable` as PARAMETERS `R : Rules`.
The texts are copies, made by a script; `P1300Same.lean` proves by `rfl` that the present
readers give back the constants of `I01`. First part: from a piece to its block. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1300.At
open I01

structure Rules where
  inputs : ∀ {x : PalmSample}, MosaicPiece x → List (List (ℕ × ℕ))
  owned : ∀ {x : PalmSample}, MosaicPiece x → Set (S03.TutteSide (ST1.representative x.2.1.1.1))
  clause : FiniteChartCode → Prop → Prop

/-- The readers which stand in `I01`. -/
def now : Rules := ⟨MosaicPiece.inputs, MosaicPiece.ownedDarts, fun c S => (S ∧ ∀ g ∈ c.groups, g.Nodup) ∧
  ∀ (b b' : Fin c.blocks) (i : ℕ), SlotRowQuery.terminal i ∈ c.rows[b] →
    SlotRowQuery.terminal i ∈ c.rows[b'] → b = b'⟩

def fixed : Rules := ⟨P1300.inputs, P1300.ownedDarts, fun c S => (S ∧ ∀ g ∈ c.groups, g.Nodup) ∧
  ∀ (b b' : Fin c.blocks) (i : ℕ), SlotRowQuery.terminal i ∈ c.rows[b] →
    SlotRowQuery.terminal i ∈ c.rows[b'] → b = b'⟩

variable (R : Rules)

def PiecesDisjoint (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) : Prop :=
  (finiteMosaicPieces x P h m).Pairwise (fun p q => Disjoint (R.owned p) (R.owned q)) ∧
  (∀ p ∈ finiteMosaicPieces x P h m, ∀ a t, p.request = .terminal a t →
    ∃ z, p.after = some z ∧ 0 < z.disk.filling.1) ∧
  (finiteMosaicPieces x P h m).Pairwise MosaicPiece.Apart

def finiteMosaicAdmissible (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) : Prop :=
  marksHaveShape (mosaicRequests h) m ∧
  (∀ p ∈ finiteMosaicPieces x P h m, p.Valid P (mosaicRequests h) m) ∧
  (finiteMosaicPieces x P h m).Pairwise MosaicPiece.Separate ∧
  (⋃ p ∈ finiteMosaicPieces x P h m, p.cell) = Set.univ ∧
  (finiteMosaic x P h m).Interior ∧ (finiteMosaic x P h m).Ordered ∧
  (finiteMosaic x P h m).NoTerminalReuse ∧
  (mosaicSchema (mosaicRequests h)).first.Nodup ∧ PiecesDisjoint R x P h m ∧
  (∀ r ∈ mosaicRequests h, ∀ s ∈ mosaicRequests h,
    ∀ i ≤ r.address.length, ∀ j ≤ s.address.length, ∀ c d,
      mosaicCaller x (r.address.take i) = some c →
      mosaicCaller x (s.address.take j) = some d →
      c.disk.key = d.disk.key → r.address.take i = s.address.take j)

def eventuallyAdmissible {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop :=
  ∀ᶠ j in atTop, finiteMosaicAdmissible R (p.finite j ω) (p.scale j) h m

def HasMosaicLimits {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) : Prop :=
  ∀ h, ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw,
    eventuallyAdmissible R p ω h m → ∀ i < (mosaicRequests h).length,
      SpatialSetLimit (fun j => retainedCell p j ω h m i)
        (spatialUpperLimit (fun j => retainedCell p j ω h m i)) ∧
      SpatialSetLimit (fun j => retainedStar p j ω h m i)
        (spatialUpperLimit (fun j => retainedCell p j ω h m i)) ∧
      Tendsto (fun j => retainedArea p j ω h m i) atTop
        (𝓝 (liminf (fun j => retainedArea p j ω h m i) atTop)) ∧
      Tendsto (fun j => retainedPerimeter p j ω h m i) atTop
        (𝓝 (liminf (fun j => retainedPerimeter p j ω h m i) atTop))

def IsMarkedPrimaryExtraction {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) : Prop :=
  IsPrimaryExtraction p ∧ HasMosaicLimits R p

def chartInterface (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (q : BoundaryPort) : List (ℕ × ℕ) :=
  match (finiteMosaicPieces x P h m)[q.1]? with
  | none => []
  | some z => ((if q.2.1 then z.outputs else R.inputs z)[q.2.2]?).getD []

def chartTransport (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (source consumer : BoundaryPort) (reversed : Bool) (r : ℕ) : Option ℤ :=
  (transportValues (chartInterface R x P h m source)
    (chartInterface R x P h m consumer) reversed)[r]?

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
      chartTransport R x P k.requests m s c rev r

def transportRows (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (group : List ℕ) : List SlotRowQuery :=
  (group.flatMap (piecePorts · true)).flatMap fun s =>
    (group.flatMap (piecePorts · false)).flatMap fun t =>
      let rev := transportReversed (chartInterface R x P h m s) (chartInterface R x P h m t)
      (List.range (transportValues (chartInterface R x P h m s)
        (chartInterface R x P h m t) rev).length).flatMap fun r =>
          [.transport s t rev r, .threshold s t rev r]

def finiteChartCode (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (groups : List (List ℕ)) : FiniteChartCode where
  key := chartKey x h
  groups := groups
  ports := portSignature ((chartPorts h true ++ chartPorts h false).map
    fun q => (chartInterface R x P h m q).map Prod.fst)
  transports := (chartPorts h true).flatMap fun s => (chartPorts h false).map fun t =>
    let rev := transportReversed (chartInterface R x P h m s) (chartInterface R x P h m t)
    transportSignature (chartInterface R x P h m s) (chartInterface R x P h m t) rev
  rows := groups.map fun g =>
    (g.flatMap (pieceRows h) ++ transportRows R x P h m g).dedup

def Realized (c : FiniteChartCode) (x : PalmSample)
    (P : ℝ) (m : MosaicMarks) : Prop :=
  finiteMosaicAdmissible R x P c.key.requests m ∧
  finiteChartCode R x P c.key.requests m c.groups = c

def RowCompiles (c : FiniteChartCode) (q : SlotRowQuery)
    (e : S12.SlotExpression c.key.schema.first.length c.key.schema.chunks) : Prop :=
  ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), (Realized R c) x P m →
    slotRowValue R c.key x P m q =
      some (e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e)

def compiledRow (c : FiniteChartCode) (q : SlotRowQuery) :
    S12.SlotExpression c.key.schema.first.length c.key.schema.chunks :=
  if h : ∃ e, RowCompiles R c q e then h.choose else .unit 0

def Independent (c : FiniteChartCode) : Prop :=
  ∀ e e' : S12.SlotExpression c.key.schema.first.length c.key.schema.chunks,
    (∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), (Realized R c) x P m →
      e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e =
        e'.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e) →
    e.compile = e'.compile

def Compilable (c : FiniteChartCode) : Prop :=
  (Independent R c) ∧
    ∀ b : Fin c.blocks, ∀ i : Fin (c.dim b), ∃ e, RowCompiles R c c.rows[b][i] e

def compiledProgram (c : FiniteChartCode) :
    S12.ProjectionProgram c.key.schema.first.length c.key.schema.chunks c.blocks c.dim where
  row b i := compiledRow R c c.rows[b][i]
  kind b i := c.rows[b][i].kind
  localColumns := c.localChunks
  complexity b := c.dim b + (c.localChunks b).card + (c.groups[b.val]?.getD []).length

def Separable (c : FiniteChartCode) : Prop :=
  (Compilable R c) ∧ F07.SplitImage (compiledProgram R c).compile.M ∧
  R.clause c (∀ b (z : F07.IntVec (firstPositions c b).length),
    ∃ y : F07.IntVec c.key.schema.first.length,
    (LinearMap.funLeft ℤ ℤ (fun i => (firstPositions c b)[i]))
      ((compiledProgram R c).compile.M y b) = z) ∧
  ∀ b a, a ∉ c.localChunks b →
    (compiledProgram R c).compile.column a b ∈ (compiledProgram R c).compile.lattice b

def chartReferenceRecipe (c : FiniteChartCode) (b : Fin c.blocks) :=
  localReferenceRecipe (compiledProgram R c) b (compiledLayout c b)

def chartReferenceLaw (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) :=
  S13.referenceExperiment (chartReferenceRecipe R c b) P

def referenceBlockLaw (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) :
    Measure (BlockAtom c b) := chartReferenceLaw R c b P

def actualBlockAtom (c : FiniteChartCode) (b : Fin c.blocks)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) : BlockAtom c b :=
  ((actualReferenceRaw c b x P m,
    (compiledProgram R c).eval (chartCoordinates c.key x P m).Y
      (chartCoordinates c.key x P m).e b),
    fun i => (((finiteMosaicPieces x P c.key.requests m)[(compiledLayout c b).terminals[i]]?).bind
      (·.terminalDisk)).getD ⟨0,S03.pointDisk⟩)

def actualBlockDisk (c : FiniteChartCode) (b : Fin c.blocks)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) :
    Option (EmbeddedDisk (ST1.representative x.2.1.1.1)) := do
  if (blockDisks (actualBlockAtom R c b x P m)).length ≤ i then none else do
    let d := blockDiskAt (actualBlockAtom R c b x P m) i
    if d.2.1 then
      let s ← (compiledLayout c b).sweeps[d.2.2.1]?
      let piece ← pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s
      let event ← piece.events[d.2.2.2]?
      pure event.child
    else
      let t ← (compiledLayout c b).terminals[d.2.2.1]?
      let piece ← (finiteMosaicPieces x P c.key.requests m)[t]?
      piece.terminalCell

/-- `P2243.plainSeeds` for the readers R. -/
def plainSeeds (c : FiniteChartCode) (b : Fin c.blocks)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) : BlockSeeds := fun i =>
  match actualBlockDisk R c b x P m i with
  | none => fun k => augmentationSeed x.2.1.2
      [Encodable.encode c,b.val,i,k.1.val,Encodable.encode k.2.1] k.2.2
  | some D => match joinedDisk D.filling.2 with
    | none => fun k => augmentationSeed x.2.1.2
        [Encodable.encode c,b.val,i,k.1.val,Encodable.encode k.2.1] k.2.2
    | some J => localizedDiskSeeds x.2.1 D J

def actualBlockSeeds (c : FiniteChartCode) (b : Fin c.blocks)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) : BlockSeeds := fun i k =>
  let A := actualBlockAtom R c b x P m
  match P2243.headSlot c b with
  | none => plainSeeds R c b x P m i k
  | some n => if i = (blockDisks A).length ∧ k = P2243.showKey then
      P2243.shift (P2243.panelHead x) (P2243.firstRun A n) (plainSeeds R c b x P m i k)
    else plainSeeds R c b x P m i k

def actualBlockPair (c : FiniteChartCode) (b : Fin c.blocks)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) (r : LocalReading c b) :
    BlockParameter × BlockPayload :=
  let a := actualBlockAtom R c b x P m
  (blockParameter a P,blockPayload a (actualBlockSeeds R c b x P m) P r)

def augmentedReferenceLaw (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) :=
  (referenceBlockLaw R c b P).prod blockSeedsLaw

def referencePairLaw (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ)
    (r : LocalReading c b) :
    Measure (BlockParameter × BlockPayload) :=
  (augmentedReferenceLaw R c b P).map
    (fun z => (blockParameter z.1 P,blockPayload z.1 z.2 P r))

end CriticalFK.P1300.At

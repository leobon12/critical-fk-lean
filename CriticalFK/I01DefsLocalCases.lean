import CriticalFK.I01DefsLocalReadouts
import CriticalFK.I01DefsSweepPrefixes

/-! Macroscopic coordinates, closed viable cases and the assembled local
readout experiment of P7.9. Every case below is computed as a limit of actual
common interface arcs; none is chosen to make a locality assertion true. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- Compact sets are read by their distance functions; empty is ⊤. -/
abbrev SetReader := ST1.Sphere → ℝ≥0∞
def setReader (K : Set ST1.Sphere) : SetReader := fun y => Metric.infEDist y K

/-- The payload without the readings of the local family; P7.9 compares only
paths, volumes, scalar labels and continuation trees macroscopically. -/
abbrev PayloadShape := (ℕ → S12.SidePath × ℝ≥0∞ × (ℕ → ℝ)) × (ℕ → S12.PrimaryInput)
def payloadShape (u : BlockPayload) : PayloadShape :=
  (fun i => ((u.1 i).1,(u.1 i).2.1,(u.1 i).2.2.1),u.2)

/-- Primary tree, block coordinates, all first-scale coordinates over P, all
running minima over P, and the placed cells and stars of all pieces. -/
abbrev ChartMacro (c : FiniteChartCode) :=
  (S12.PrimaryInput × (Fin c.blocks → BlockParameter × PayloadShape)) ×
    (ℕ → ℝ) × (ℕ → ℝ × ℝ) × (ℕ → SetReader × SetReader)

instance payloadShapeTopology : TopologicalSpace PayloadShape :=
  @instTopologicalSpaceProd _ _ inferInstance inferInstance
instance payloadShapeMeasurable : MeasurableSpace PayloadShape :=
  @Prod.instMeasurableSpace _ _ inferInstance inferInstance
instance chartMacroTopology (c : FiniteChartCode) : TopologicalSpace (ChartMacro c) :=
  @instTopologicalSpaceProd _ _ (@instTopologicalSpaceProd _ _ inferInstance
    (@Pi.topologicalSpace _ _ fun _ => @instTopologicalSpaceProd _ _ inferInstance
      payloadShapeTopology)) inferInstance

def macroCoordinates (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    ℕ → ℝ := fun i =>
  if h : i < c.key.schema.first.length then
    ((chartCoordinates c.key x P m).Y ⟨i,h⟩ : ℝ) / P else 0

def macroMinima (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    ℕ → ℝ × ℝ := fun i => match (finiteMosaicPieces x P c.key.requests m)[i]? with
  | none => (0,0)
  | some p => ((p.rawMinimum .left : ℝ) / P, (p.rawMinimum .right : ℝ) / P)

def realizedMacro (c : FiniteChartCode) (r : ChartRealization) : ChartMacro c :=
  let ps := finiteMosaicPieces r.sample r.scale c.key.requests r.marks
  ((finitePrimary r.sample r.scale (pairAreaUnit r.scale),
      fun b => let z := actualBlockPair c b r.sample r.scale r.marks (fun _ _ => 0)
        (z.1,payloadShape z.2)),
    macroCoordinates c r.sample r.scale r.marks, macroMinima c r.sample r.scale r.marks,
    fun i => (setReader (((ps[i]?).map (fun p => r.placement '' p.cell)).getD ∅),
      setReader (((ps[i]?).map (fun p => r.placement '' p.star)).getD ∅)))

section limits
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)

def limitCoordinate (c : FiniteChartCode) (z : Ω × MosaicMarks) (i : ℕ) : ℝ :=
  liminf (fun j => macroCoordinates c (p.finite j z.1) (p.scale j) z.2 i) atTop

/-- Limits along the common extraction. Their existence belongs to
`HasMosaicLimits` and `IsBlockExtraction`; it is not asserted here. -/
def limitMacro (L : BlockLimits Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) :
    ChartMacro c :=
  (((p.limit z.1).tree, fun b => ((L.actual c b z).1,payloadShape (L.actual c b z).2)), limitCoordinate p c z,
    (fun i => (liminf (fun j => (macroMinima c (p.finite j z.1) (p.scale j) z.2 i).1) atTop,
      liminf (fun j => (macroMinima c (p.finite j z.1) (p.scale j) z.2 i).2) atTop)),
    fun i => (setReader (spatialUpperLimit fun j => retainedCell p j z.1 c.key.requests z.2 i),
      setReader (spatialUpperLimit fun j => retainedStar p j z.1 c.key.requests z.2 i)))

/-- The physical side with a given occurrence label. -/
def labelSide {n : ℕ+} (M : ST1.Decorated n) (v : ℕ) : Option (S03.TutteSide M) :=
  if h : ∃ a : S03.TutteSide M, sideNumber a = v then some h.choose else none

def placedLabel (j : ℕ) (ω : Ω) (v : ℕ) : Set ST1.Sphere :=
  p.placement ω j '' ((labelSide (ST1.representative (p.finite j ω).2.1.1.1) v).map
    (tutteSideTrace _)).getD ∅

def placedOrigin (j : ℕ) (ω : Ω) (v : Option ℕ) : ST1.Sphere :=
  ((v.bind (labelSide (ST1.representative (p.finite j ω).2.1.1.1))).map
    (fun a => p.placement ω j (sideOrigin _ a))).getD (rationalCenter (0,0,0))

def interfaceAt (c : FiniteChartCode) (z : Ω × MosaicMarks) (q : BoundaryPort) (j : ℕ) :=
  chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 q

def interfaceArc (c : FiniteChartCode) (z : Ω × MosaicMarks) (q : BoundaryPort) :
    Set ST1.Sphere :=
  spatialUpperLimit fun j => ⋃ a ∈ interfaceAt p c z q j, placedLabel p j z.1 a.1

/-- The source indices of one branch at stage j. -/
def branchIndices (c : FiniteChartCode) (z : Ω × MosaicMarks) (s t : BoundaryPort)
    (rev : Bool) (k j : ℕ) : List ℕ :=
  (interfaceAt p c z s j).filterMap fun a =>
    if ∃ b ∈ interfaceAt p c z t j, b.1 = a.1 ∧
      some ((b.2 : ℤ) - (if rev then -1 else 1) * (a.2 : ℤ)) =
        chartTransport (p.finite j z.1) (p.scale j) c.key.requests z.2 s t rev k
    then some a.2 else none

def branchValue (c : FiniteChartCode) (z : Ω × MosaicMarks) (s t : BoundaryPort)
    (rev : Bool) (k j : ℕ) : ℤ :=
  (chartTransport (p.finite j z.1) (p.scale j) c.key.requests z.2 s t rev k).getD 0

/-- The two occurrences of every label of one branch, with their positions. -/
def matchedOccurrences (source consumer : List (ℕ × ℕ)) (rev : Bool) (offset : Option ℤ) :
    List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  source.flatMap fun a => (consumer.filter fun b => b.1 = a.1 ∧
    some ((b.2 : ℤ) - (if rev then -1 else 1) * (a.2 : ℤ)) = offset).map (a, ·)

/-- The match whose source position is nearest to u; the first one of two. -/
def nearestMatch (u : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) → Option ((ℕ × ℕ) × (ℕ × ℕ))
  | [] => none
  | q :: qs => match nearestMatch u qs with
    | none => some q
    | some r => if Nat.dist u q.1.2 ≤ Nat.dist u r.1.2 then some q else some r

def branchMatchAt (c : FiniteChartCode) (z : Ω × MosaicMarks) (s t : BoundaryPort)
    (rev : Bool) (k j : ℕ) (u : ℝ) : Option ((ℕ × ℕ) × (ℕ × ℕ)) :=
  nearestMatch ⌊u * p.scale j⌋₊ (matchedOccurrences (interfaceAt p c z s j) (interfaceAt p c z t j)
    rev (chartTransport (p.finite j z.1) (p.scale j) c.key.requests z.2 s t rev k))

/-- The closed viable prefix of one branch: a limit interval in the source
coordinate, possibly one point. The oriented lengths are read at its left end. The two
points are read at the matched occurrences NEAREST to u: at an end of the interval the
exact position need not be matched at any finite size (P552, 2). `[lo,hi]` comes from
the actual matches, so it already obeys the binding minimum, and `tests` is empty; the
strict integer test of U7.8a compares the raw minimum, which is in the raw data, with
the translated position, so the threshold row is the translation row. -/
def viableCase (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks)
    (s t : BoundaryPort) (rev : Bool) (k : ℕ) :
    S12.ViableCase c.key.schema.first.length c.key.schema.chunks ST1.Sphere :=
  let sign : ℤ := if rev then -1 else 1
  let lo := liminf (fun j => (((branchIndices p c z s t rev k j).min?.getD 0 : ℕ) : ℝ) /
    p.scale j) atTop
  { lo := lo
    hi := limsup (fun j => (((branchIndices p c z s t rev k j).max?.getD 0 : ℕ) : ℝ) /
      p.scale j) atTop
    tests := []
    sourcePoint := fun u => limUnder atTop fun j => placedOrigin p j z.1
      ((branchMatchAt p c z s t rev k j u).map (·.1.1))
    transportedPoint := fun u => limUnder atTop fun j => placedOrigin p j z.1
      ((branchMatchAt p c z s t rev k j u).map (·.2.1))
    threshold := id
    anchorRow := (compiledRow c (.threshold s t rev k)).compile
    consumerRow := (compiledRow c (.transport s t rev k)).compile
    sourceArc := interfaceArc p c z s
    consumerArc := interfaceArc p c z t
    thresholdArc := interfaceArc p c z s
    sourceLength := liminf (fun j => ((branchValue p c z s t rev k j : ℝ)) / p.scale j) atTop +
      sign * lo
    consumerLength := sign * lo
    thresholdLength := sign * lo
    macroscopicY := fun i => limitCoordinate p c z i
    kept := decide (SlotRowQuery.threshold s t rev k ∈ c.rows[b]) }

/-- Every consumer row of a block gives its case, in the fixed row order. -/
def viableCases (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) :
    List (S12.ViableCase c.key.schema.first.length c.key.schema.chunks ST1.Sphere) :=
  c.rows[b].filterMap fun q => match q with
    | .transport s t rev k => some (viableCase p c b z s t rev k)
    | _ => none

/-- The owner's record for one chart. No field asserts the locality, the
exactness of a row or the existence of a decoder. -/
def chartReadouts (L : BlockLimits Ω) {B : ℕ} (buffers : S12.PrivateBuffers B ST1.Sphere)
    (c : FiniteChartCode) (bound : ℕ) :
    S12.LocalReadoutExperiment (Ω × MosaicMarks) ChartRealization (ChartMacro c) (ChartRaw c)
      ST1.Sphere c.key.schema.first.length c.key.schema.chunks c.blocks c.dim where
  law := compiledChartLaw p buffers (Encodable.encode (c,bound))
  historyIndex _ := Encodable.encode c
  program _ := compiledProgram c
  raw := chartRaw c
  Y r := (chartCoordinates c.key r.sample r.scale r.marks).Y
  discrepancy r := (chartCoordinates c.key r.sample r.scale r.marks).e
  scale := ChartRealization.scale
  macroscopic := realizedMacro c
  limit := limitMacro p L c
  admissible := {r | c.Realized r.sample r.scale r.marks}
  readout r b := buffered ((chartBuffers buffers c).inner b) r
  actualParameters _ r b i := (slotRowValue c.key r.sample r.scale r.marks c.rows[b][i]).getD 0
  cases z b := viableCases p c b z
  buffers := chartBuffers buffers c

end limits
end CriticalFK.I01

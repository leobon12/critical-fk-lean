import CriticalFK.I01DefsActual10Records
import CriticalFK.S20DefsCertificates

/-! The completions of a buffered record inside the balanced disks, and the
universal separator test of Section 10.5, pp.186--196. The carrier consists of the
exactly realized samples only; the ordinary comparison samples are kept apart. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Classical BigOperators ENNReal
namespace CriticalFK.I01

/-- The exact realization of one sample: joined sphere, code and drawn curve. This
is the event of `SegmentGeometryRealization` and `DiskEncoding`, of probability one. -/
def SegmentRealized (red : Bool) (z : FiniteBalancedSample) : Prop := ∃ J,
  Coloured.joinedAt red z.disk.1 = some J ∧ Coloured.ExactAt red J ∧
  Encodes z.disk.1 z.disk.2 z.code ∧
  (Coloured.segmentAt red J z.disk.2).length = z.word.length+1 ∧
  Continuous (Coloured.pointAt red J z.disk.2) ∧
  range (Coloured.curveAt red J z.disk.2) ⊆ J.place '' (Coloured.interiorAt red J).cell

abbrev BalancedCompletion (red : Bool) (d : ℕ) :=
  {x : HelperSample × (Fin d → ℤ) // SegmentRealized red x.1.main}

def BalancedCompletion.joined {red : Bool} {d : ℕ} (m : BalancedCompletion red d) :
    JoinedDisk m.1.1.main.1 m.1.1.main.disk.1 := m.2.choose

/-- Incidence names. They are functions of the retained record alone, so a name
means the same occurrence in every completion of the record. -/
structure IncidenceNames where
  slots : PassageRecord → Fin 3 → ℕ → List ℕ
  pairings : PassageRecord → Fin 3 → ℕ → List (ℕ × ℕ)
  rotations : PassageRecord → Fin 3 → ℕ → List (List ℕ)
  rootSectors : PassageRecord → Fin 3 → ℕ → List ℕ
  outer : PassageRecord → Bool → List ℕ
  inner : PassageRecord → Bool → List ℕ
  gluing : PassageRecord → Bool → List (ℕ × ℕ)
  corners : PassageRecord → Bool → List (ℕ × ℕ)
  direct : PassageRecord → List (List ℕ)

def IncidenceNames.block (N : IncidenceNames) (R : PassageRecord) (j : Fin 3)
    (B : S20.RawBlock S20.DiskPayload) : S20.RawBlock S20.DiskPayload :=
  ⟨B.first, B.moves.mapIdx fun i m =>
    ⟨m.step,m.filling,N.slots R j i,N.pairings R j i,N.rotations R j i,N.rootSectors R j i⟩⟩

def IncidenceNames.chunk (N : IncidenceNames) (R : PassageRecord) (b : Bool)
    (g : S20.SeamChunk) : S20.SeamChunk :=
  ⟨g.outerAnchor,g.innerAnchor,g.runs,N.outer R b,N.inner R b,N.gluing R b,N.corners R b⟩

/-- Only the naming entries are changed; words, fillings, runs, offsets and tags
of the record stay as they are. -/
def IncidenceNames.apply (N : IncidenceNames) (R : PassageRecord) : PassageRecord :=
  { R with
    before := N.block R 0 R.before
    after := N.block R 1 R.after
    seam := R.seam.map fun g => (N.chunk R false g.1, N.chunk R true g.2)
    directIntervals := N.direct R
    helper := R.helper.map (N.block R 2) }

section Certificate
variable {red : Bool} {d : ℕ} (a : Fin d) (C : S20.SeparatorCertificate) (m : BalancedCompletion red d)

def completionBase : ℕ := (m.1.2 a).toNat

/-- Sides of candidate `j` along the tip before (or after) the tested time. -/
def candidateSides (j : ℕ) (late : Bool) : List Bool :=
  let g := finiteBalancedGeometry red m.1.1.main
  let times := if late then (List.range (m.1.1.main.word.length+1)).drop (completionBase a m)
    else List.range (completionBase a m + 1)
  (times.map fun u => decide (g.trajectory u ∈ (g.candidates j).side)).destutter (· ≠ ·)

/-- Steps outside the two retained blocks whose tip piece meets the boundary of candidate `j`. -/
def candidateVisits (e : PassageCase) (r : ℝ) (j : ℕ) : Finset ℕ :=
  let g := finiteBalancedGeometry red m.1.1.main
  let t := completionBase a m
  (Finset.range m.1.1.main.word.length).filter fun u =>
    ¬ ((t - outerCut e r false ≤ u ∧ u < t - innerCut e r) ∨
      (t + innerCut e r ≤ u ∧ u < t + outerCut e r true)) ∧
    ∃ v ∈ Icc (u : ℝ) (u+1), g.trajectory v ∈ range (g.candidates j).boundary

/-- Candidate `j` is the path of the certificate, read through one embedding of its
incidences into the original primal map; its side contains the tested tip, the tip changes
sides as recorded, and no omitted step meets the path. The last clauses exclude a copy of the
same finite annulus elsewhere in the completion, and the same path with another cap. -/
def CertificateMatches (e : PassageCase) (r : ℝ) (j : ℕ) : Prop :=
  let g := finiteBalancedGeometry red m.1.1.main
  let w := g.candidates j
  (∃ e : ℕ → ST1.Dart (ST4.size m.joined.index),
    S20.IncidenceEmbedding (ST1.representative m.joined.sample.1).1.val C e ∧
    w.vertices.length = C.pathOrder.length ∧
    ∀ (i v x : ℕ), w.vertices[i]? = some v → C.pathOrder[i]? = some x →
      siteDart m.joined.index v = e x) ∧
  S19.ValidSeparator g w ∧ g.trajectory (completionBase a m) ∈ w.side ∧
  candidateSides a m j false = C.beforeSides ∧ candidateSides a m j true = C.afterSides ∧
  candidateVisits a m e r j = ∅

/-- Least matching candidate; otherwise a code without vertices, never valid. -/
def certificateIndex (e : PassageCase) (r : ℝ) : ℕ :=
  if h : ∃ j, CertificateMatches a C m e r j then Nat.find h else
    Encodable.encode (([],[],(0,(0,0)),true,(false,0),(false,0)) : SeparatorCode)

/-- Changes of side along the tip before (or after) the tested time. -/
def certificateSides (e : PassageCase) (r : ℝ) (late : Bool) : List Bool :=
  candidateSides a m (certificateIndex a C m e r) late

/-- Steps outside the two retained blocks whose tip piece meets the boundary. -/
def certificateVisits (e : PassageCase) (r : ℝ) : Finset ℕ :=
  candidateVisits a m e r (certificateIndex a C m e r)

end Certificate

def levelTime (c : S20.ScaleParameters) (s : S20.LargeParameters) (i : ℤ) : ℝ :=
  S20.tangentTime s (Real.log c.shellRatio * i)
def levelPerimeter (c : S20.ScaleParameters) (s : S20.LargeParameters) (i : ℤ) : ℝ :=
  S20.tangentPerimeter s (Real.log c.shellRatio * i)

def testGrid (c : S20.ScaleParameters) (s : S20.LargeParameters) : ℕ :=
  S19.gridSpacing s.T c.exponents.b s.N

/-- The buffered part of the lift, projected to its retained record. -/
def liftedRecords (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (e : PassageCase) (a : Fin c.moment)
    (n : ℕ) (i : ℤ) : Measure PassageRecord :=
  let r := levelTime c (s n) i
  let P := levelPerimeter c (s n) i
  ((S20.liftedLaw c (helperExperiment c buffers s interval) n).restrict
    {x | S20.Buffered e.regime r P (buffersOf e r P (testGrid c (s n)) (actualView e r a x))
      e.hasHelper (decide (e.kind ≠ .none)) false}).map fun x => passageRecord e r P (actualView e r a x)

/-- The passage model at the levels `level n`. Its field `ordinary` is not used:
ordinary samples are no completions (p.187). -/
def passageModel (N : IncidenceNames) (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (e : PassageCase) (a : Fin c.moment)
    (level : ℕ → ℤ) : S20.PassageModel (BalancedCompletion buffers.red c.moment) where
  realizes _ := True
  disk m := ⟨m.1.1.main.1,m.1.1.main.disk.1⟩
  read n m := N.apply (passageRecord e (levelTime c (s n) (level n)) (levelPerimeter c (s n) (level n))
    (actualView e (levelTime c (s n) (level n)) a m.1))
  omitted n m := if m.1.1.main.1 = (s n).p then
    buffersOf e (levelTime c (s n) (level n)) (levelPerimeter c (s n) (level n))
      (testGrid c (s n)) (actualView e (levelTime c (s n) (level n)) a m.1) else failedBuffers
  geometry m := finiteBalancedGeometry buffers.red m.1.1.main
  map m := ⟨ST4.size m.joined.index,(ST1.representative m.joined.sample.1).1⟩
  certificateIndex C n m := certificateIndex a C m e (levelTime c (s n) (level n))
  sideTrace C n m late := certificateSides a C m e (levelTime c (s n) (level n)) late
  omittedVisits C n m := certificateVisits a C m e (levelTime c (s n) (level n))
  ordinary _ := 0
  reference n := (referenceRecord e (levelTime c (s n) (level n))
    (levelPerimeter c (s n) (level n))).map N.apply
  lifted n := (liftedRecords c buffers s interval e a n (level n)).map N.apply
  regular n := N.apply '' {R | RegularRecord e (levelTime c (s n) (level n))
    (levelPerimeter c (s n) (level n)) R}
  regime := e.regime
  timeUnit n := levelTime c (s n) (level n)
  perimeterUnit n := levelPerimeter c (s n) (level n)
  costUnit := S18.scale A
  parameters := s
  scales := c
  goodBuffers := buffers

theorem apply_tags (N : IncidenceNames) (R : PassageRecord) : (N.apply R).tags = R.tags := rfl
theorem apply_offsets (N : IncidenceNames) (R : PassageRecord) :
    (N.apply R).mainOffsets = R.mainOffsets ∧ (N.apply R).helperOffsets = R.helperOffsets :=
  ⟨rfl,rfl⟩

end CriticalFK.I01

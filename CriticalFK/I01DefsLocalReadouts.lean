import CriticalFK.ST4Finite
import CriticalFK.I01DefsProjections
import CriticalFK.I01DefsPolygonal
import CriticalFK.I01DefsVariational
import CriticalFK.S12StatementsAffine

/-! P7.9 on the actual finite charts. A realization is a finite sample with a
drawing and marks. The decoder of P7.9 sees, for each patch, only the retained
raw pieces: their intrinsic dart lists, internal incidences and placed flags,
and the integer rows. Global flag numbers are NOT passed to it, so the gluings
between different pieces have to come from the rows. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01

structure ChartRealization where
  sample : PalmSample
  scale : ℝ
  marks : MosaicMarks
  placement : ST1.FlagSphere (ST1.representative sample.2.1.1.1).1.val ≃ₜ ST1.Sphere

/-- The intrinsic order of the darts of a decorated disk. -/
def diskDarts {p : ℕ} : (D : S03.Disk p) → List (S03.DiskDart D)
  | .inl _ => []
  | .inr T => (List.finRange T.1).flatMap fun i => [(i,false),(i,true)]

def EmbeddedDisk.sides {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) :
    List (S03.TutteSide M) := (diskDarts D.filling.2).map D.dart

def PeelState.activeSides {n : ℕ+} {M : ST1.Decorated n} (z : PeelState M) :
    List (S03.TutteSide M) := z.disk.sides.filter fun a => sideNumber a = z.frame.active

def RingPanel.sides {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) (lo hi : ℕ) :
    List (S03.TutteSide M) :=
  (((List.finRange r.length).filter fun i => lo ≤ r.baseIndex i ∧ r.baseIndex i < hi).filterMap
    r.flag).map Sum.inl

/-- All Tutte sides of a retained piece in the order of its raw word. -/
def MosaicPiece.sides {x : PalmSample} (p : MosaicPiece x) :
    List (S03.TutteSide (ST1.representative x.2.1.1.1)) :=
  match p.request with
  | .fresh _ => []
  | .central _ _ | .chunk _ _ _ _ => p.panel.sides p.outerStart p.outerStop
  | .face _ _ => p.panel.sides 0 p.panel.outer
  | .terminal _ _ => (p.after.map (·.disk.sides)).getD []
  | .bridge _ _ => (p.before.map (·.activeSides)).getD []
  | .sweep _ _ _ => (List.finRange p.events.length).flatMap fun (i : Fin p.events.length) =>
      match p.eventBefore i with
      | none => []
      | some z => z.activeSides ++
          (match (p.events.get i).step with
            | .bridge _ _ => []
            | .face _ _ => (facePanel x.2.1 z (p.events.get i)).sides 0
                (facePanel x.2.1 z (p.events.get i)).outer) ++ (p.events.get i).child.sides

/-- Internal incidences (flip, rotation, same triangle), local types (present,
crossed, retained edge) and placed flags, all in the intrinsic order. -/
abbrev PieceRaw := (ℕ → ℕ → Bool × Bool × Bool) × (ℕ → Bool × Bool × Bool) ×
  (ℕ → Bool → ST1.Triangle → ST1.Sphere)

def sideFlag {n : ℕ+} (M : ST1.Decorated n) (b : Bool) : S03.TutteSide M → ST1.Flag n
  | .inl t => if b then S03.seam M t else t
  | .inr q => if b then S03.seam M (S03.triangleFlag M q) else S03.triangleFlag M q

def pieceRaw (r : ChartRealization) (sides : List (S03.TutteSide
    (ST1.representative r.sample.2.1.1.1))) : PieceRaw :=
  let M := ST1.representative r.sample.2.1.1.1
  (fun k l => match sides[k]?, sides[l]? with
      | some a, some b => (decide (S03.tutteFlip M a = b), decide (S03.tutteNext M a = b),
          decide (S03.triangleOf M (sideFlag M false a) = S03.triangleOf M (sideFlag M false b)))
      | _, _ => (false,false,false),
    fun k => match sides[k]? with
      | some a => (true, decide (∃ t, a = .inl t), decide ((sideFlag M false a).1.1 ∈ M.2))
      | none => (false,false,false),
    fun k b q => match sides[k]? with
      | some a => r.placement (ST1.flagInclusion M.1.val (sideFlag M b a) q)
      | none => rationalCenter (0,0,0))

abbrev ChartRaw (c : FiniteChartCode) := (b : Fin c.blocks) → BlockAtom c b × (ℕ → PieceRaw)

instance pieceRawMeasurable : MeasurableSpace PieceRaw := inferInstance

instance chartRawMeasurable (c : FiniteChartCode) : MeasurableSpace (ChartRaw c) :=
  @MeasurableSpace.pi _ _ fun _ => @Prod.instMeasurableSpace _ _ inferInstance inferInstance

def chartRaw (c : FiniteChartCode) (r : ChartRealization) : ChartRaw c := fun b =>
  (actualBlockAtom c b r.sample r.scale r.marks, fun i =>
    match (c.groups[b.val]?.getD [])[i]? with
    | none => pieceRaw r []
    | some k => match (finiteMosaicPieces r.sample r.scale c.key.requests r.marks)[k]? with
      | none => pieceRaw r []
      | some p => pieceRaw r p.sides)

/-- The same buffers, indexed by the blocks of a chart. A chart code with
another number of blocks never occurs for these buffers. -/
def chartBuffers {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (c : FiniteChartCode) :
    S12.PrivateBuffers c.blocks ST1.Sphere :=
  if h : c.blocks = B then ⟨fun i => b.inner (i.cast h), fun i => b.protection (i.cast h),
    fun i => b.buffer (i.cast h)⟩ else ⟨fun _ => ∅, fun _ => ∅, fun _ => ∅⟩

/-- A primal walk drawn on the flag sphere itself, before any uniformization. -/
def edgeSpherePoint {k : ℕ} (x : FiniteSample k) (d : DartCode) (t : ℝ) :
    ST1.FlagSphere (ST1.representative x.1.1).1.val :=
  let M := (ST1.representative x.1.1).1
  let flag : ST1.Flag (ST4.size k) := (dartOf k d, false)
  if t ≤ 1/2 then ST1.flagInclusion M.val flag (edgeTriangle (2*t))
    else ST1.flagInclusion M.val (ST1.across M.val 0 flag) (edgeTriangle (2-2*t))

def walkSpherePoint {k : ℕ} (x : FiniteSample k) (w : WalkCode) (t : ℝ) :
    ST1.FlagSphere (ST1.representative x.1.1).1.val :=
  if w.steps.isEmpty ∨ t ≤ 0 then edgeSpherePoint x (w.at 0) 0
  else if 1 ≤ t then edgeSpherePoint x (w.at w.steps.length) 0
  else edgeSpherePoint x (w.at ⌊t * w.steps.length⌋₊)
    (t * w.steps.length - ⌊t * w.steps.length⌋₊)

/-- Curves of the uniformized sphere, moved to the drawing of the realization. -/
def ChartRealization.coordinate (r : ChartRealization) : ST1.Sphere ≃ₜ ST1.Sphere :=
  if h : ∃ f : ST1.Sphere ≃ₜ ST1.Sphere, ∀ z, f z = ST4.uniformization
      (ST1.representative r.sample.2.1.1.1).1 r.sample.2.1.1.2 (r.placement.symm z)
  then h.choose else Homeomorph.refl _

/-- Test number k with cost number zero (primal edges) or one (extremal length
of all curves on the actual flags). Only tests confined to `K` are read. -/
def buffered (K : Set ST1.Sphere) (r : ChartRealization) (k : ℕ) : ℝ≥0∞ :=
  let t := tests k.unpair.1 k.unpair.2.unpair.1
  if closure t.confinement ⊆ K then
    if k.unpair.2.unpair.2 = 0 then
      ⨅ w : {w : WalkCode // w.Valid r.sample.2.1 ∧
        t.Reads (fun s => r.placement (walkSpherePoint r.sample.2.1 w s))},
        (w.val.steps.length : ℝ≥0∞)
    else S15.extremalLength S15.roundArea
      {γ | t.Accepts (S12.curveRead ((⟨r.coordinate.symm, r.coordinate.symm.continuous⟩ :
        C(ST1.Sphere,ST1.Sphere)).comp γ))}
  else 0

example (K : Set ST1.Sphere) (r : ChartRealization) (k : ℕ)
    (h : ¬ closure (tests k.unpair.1 k.unpair.2.unpair.1).confinement ⊆ K) :
    buffered K r k = 0 := by simp [buffered, h]

end CriticalFK.I01

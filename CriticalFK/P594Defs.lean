import CriticalFK.I01StatementsActualSpatial

/-! P594: Proposition 7.19 for the maps with exactly n edges, repaired, and the vocabulary of the holes: a hole is one disk of the
exploration tree which no block and no request sees. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P594
open I01

/-- No triangle belongs to two pieces. -/
def Apart {x : PalmSample} (p q : MosaicPiece x) : Prop :=
  ∀ t : ST1.Flag (ST4.size x.1),
    ¬ (Set.range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆ p.cell ∧
      Set.range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆ q.cell)

/-- The pieces of every realization are apart. -/
def NoOverlap (c : FiniteChartCode) : Prop :=
  ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m →
    (finiteMosaicPieces x P c.key.requests m).Pairwise Apart

/-- A sweep or a terminal belongs to no block (p.126: "leave at least one positive-size
unexamined nuisance terminal (a jump interior will do)"). -/
def HasReservoir (c : FiniteChartCode) : Prop :=
  ∃ i q, (mosaicRequests c.key.requests)[i]? = some q ∧ (∀ g ∈ c.groups, i ∉ g) ∧
    (q.isSweep = true ∨ retainedTerminal c.key.requests i = true)

/-- `I01.P7_19_actual` for charts without overlap which leave a reservoir. -/
def P7_19_repaired : Prop :=
  ∀ (n : ℕ → ℕ) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (T T' : CostUnits) (F : LocalReaders) (L : BlockLimits Ω)
    (N : BlockLimits Ω'), IsSurfaceBlocks .free x T F L → IsSurfaceBlocks (.unit n) y T' F N →
    x.primary.scale = y.primary.scale →
    ∀ R, IsChartReaders x.primary L R → IsReservoirReaders y.primary N R →
      ∀ c : FiniteChartCode, c.Separable → NoOverlap c → HasReservoir c → ∀ bound : ℕ,
        S13.P7_19 (treeChartLaw y.primary N c bound) (chartExperiment x.primary L R c bound).productKernel

/-- `I01.T7_17_actual` for charts without overlap. -/
def T7_17_repaired : Prop :=
  OnCharts fun p _ L R c n => NoOverlap c → S13.T7_17 (chartExperiment p L R c n)

theorem T7_17_repaired_of (h : T7_17_actual) : T7_17_repaired :=
  fun Ω _ p F L hp R hR c hc n _ => h Ω p F L hp R hR c hc n

/-! Holes. -/

/-- The disk at address a contains the disk at address l strictly. -/
def Above (a l : S12.Address) : Prop :=
  (a = [] ∧ l ≠ [] ∧ l.head? ≠ some 0) ∨ (a ≠ [] ∧ a <+: l ∧ a ≠ l)

def diskPerimeter (a : S12.Address) (x : PalmSample) : ℕ :=
  ((finiteCaller x a).map fun d => d.disk.filling.1).getD 0

/-- Number of triangles in the disk at address a. -/
def diskSize (a : S12.Address) (x : PalmSample) : ℕ :=
  ((finiteCaller x a).map fun d => S03.diskVolume d.disk.filling.2).getD 0

/-- Number of triangles of the sphere. -/
def sphereSize (x : PalmSample) : ℕ := 2 * (x.1 + 1)

/-- The disk at address a was cut off by a step of the route of its parent: it is not the survivor
of a stopped route. -/
def CutAway (x : PalmSample) (a : S12.Address) : Prop :=
  ∃ d g, finiteCaller x a = some d ∧ finiteCaller x a.dropLast = some g ∧
    ∃ e ∈ callerTrace x.2.1 g, d = detachedCaller x.2.1 g e

/-- The disk at address l was cut off by a step of a route, no request of the chart starts inside of
it, and it belongs to a piece of no block. Whether an address is a hole does not depend on what the
disk contains. (The addresses of the requests are chronological, `mosaicCaller`, those of the disks
are the addresses of the tree, `finiteCaller`; so the disks are compared.) -/
def IsHole (c : FiniteChartCode) (P : ℝ) (l : S12.Address) (w : PalmSample × MosaicMarks) : Prop :=
  CutAway w.1 l ∧ ∃ d, finiteCaller w.1 l = some d ∧
    (∀ q ∈ mosaicRequests c.key.requests, ∀ e, mosaicCaller w.1 q.address = some e →
      ¬ Set.range e.disk.dart ⊆ Set.range d.disk.dart) ∧
    ∃ i p, (finiteMosaicPieces w.1 P c.key.requests w.2)[i]? = some p ∧ (∀ g ∈ c.groups, i ∉ g) ∧
      Set.range d.disk.dart ⊆ p.ownedDarts

/-- The chart event on the raw sample. -/
def rawChart (c : FiniteChartCode) (bound : ℕ) (P : ℝ) : Set (PalmSample × MosaicMarks) :=
  {w | boundedChartMarks c bound w.2 ∧ c.Realized w.1 P w.2}

def holeEvent (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (l : S12.Address) :
    Set (PalmSample × MosaicMarks) := rawChart c bound P ∩ {w | IsHole c P l w}

/-- Replace the area of a node. -/
def setArea (s : ℝ≥0∞) (v : Unit ⊕ S12.PrimaryNode) : Unit ⊕ S12.PrimaryNode :=
  v.map id fun v => (v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,s,v.2.2.2.2.2.2)

def nodeArea (v : Unit ⊕ S12.PrimaryNode) : ℝ≥0∞ := v.elim (fun _ => 0) fun v => v.2.2.2.2.2.1

/-- What the blocks read of a cut: axes, entry modes and continuations of the blocks. -/
abbrev LocalCut (c : FiniteChartCode) :=
  ChartScales × (Fin c.blocks → ℕ → EntryMode) × (Fin c.blocks → TreeArray)

def localCut (c : FiniteChartCode) (s : ChartCut c) : LocalCut c :=
  (s.1,(fun b => s.2.1 (some b)),fun b => s.2.2 (some b))

/-- The part of the joint limit which converges in law only. -/
abbrev LocalPart (c : FiniteChartCode) := LocalCut c × (Fin c.blocks → BlockPayload)

def rawLocal (c : FiniteChartCode) (P : ℝ) (r : ∀ b, LocalReading c b)
    (w : PalmSample × MosaicMarks) : LocalPart c :=
  (localCut c (finiteChartCut c w.1 P w.2),fun b => (actualBlockPair c b w.1 P w.2 (r b)).2)

/-- The finite tree without the disk at l: its descendants are deleted and its area is
taken away from the disks above it. -/
def outTree (P : ℝ) (l : S12.Address) (x : PalmSample) : S12.PrimaryInput := fun a =>
  if l <+: a then .inl () else
    let v := finitePrimary x P (pairAreaUnit P) a
    if Above a l then setArea (ENNReal.ofReal (pairAreaUnit P * ((diskSize a x : ℝ) - diskSize l x))) v
    else v

/-- Everything outside of the hole l: tree, blocks, the holes and perimeters at the other
addresses, the perimeter of l, and the number of triangles outside. -/
abbrev OutRead (c : FiniteChartCode) :=
  (S12.PrimaryInput × LocalPart c) × (S12.Address → Bool × ℕ) × ℕ × ℕ

def outRead (c : FiniteChartCode) (P : ℝ) (r : ∀ b, LocalReading c b) (l : S12.Address)
    (w : PalmSample × MosaicMarks) : OutRead c :=
  ((outTree P l w.1,rawLocal c P r w),
    (fun a => if l <+: a then (false,0) else (decide (IsHole c P a w),diskPerimeter a w.1)),
    diskPerimeter l w.1,sphereSize w.1 - diskSize l w.1)

end CriticalFK.P594

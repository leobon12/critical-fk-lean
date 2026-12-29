import CriticalFK.I01DefsBlockReadouts

/-! Actual local tapes and finite marked chart measures. Counting marks
are restricted to their exact shape and, when a finite measure is needed,
to a bounded rank box. Exhaustion of that box is a later obligation. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.I01

def actualBlockDisk (c : FiniteChartCode) (b : Fin c.blocks)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) :
    Option (EmbeddedDisk (ST1.representative x.2.1.1.1)) := do
  if (blockDisks (actualBlockAtom c b x P m)).length ≤ i then none else do
    let d := blockDiskAt (actualBlockAtom c b x P m) i
    if d.2.1 then
      let s ← (compiledLayout c b).sweeps[d.2.2.1]?
      let piece ← pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s
      let event ← piece.events[d.2.2.2]?
      pure event.child
    else
      let t ← (compiledLayout c b).terminals[d.2.2.1]?
      let piece ← (finiteMosaicPieces x P c.key.requests m)[t]?
      piece.terminalCell

end CriticalFK.I01

/-! The head of the central ring, shown to the block which holds the slice that begins at the marked link. -/
namespace CriticalFK.P2243
open I01

/-- The seeds of the map inside the disk number i of the block; without a disk, fresh seeds under the name of the block. -/
def plainSeeds (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : BlockSeeds := fun i =>
  match actualBlockDisk c b x P m i with
  | none => fun k => augmentationSeed x.2.1.2
      [Encodable.encode c,b.val,i,k.1.val,Encodable.encode k.2.1] k.2.2
  | some D => match joinedDisk D.filling.2 with
    | none => fun k => augmentationSeed x.2.1.2
        [Encodable.encode c,b.val,i,k.1.val,Encodable.encode k.2.1] k.2.2
    | some J => localizedDiskSeeds x.2.1 D J

/-- Number of inner bases of the central ring before its first outer base. -/
def panelHead (x : PalmSample) : ℕ :=
  ((List.finRange (centralPanel x).length).takeWhile fun i => !(centralPanel x).outerBase i).length

/-- The number, among the chunks of the block, of the slice which begins at the marked link. -/
def headSlot (c : FiniteChartCode) (b : Fin c.blocks) : Option ℕ :=
  ((List.finRange (compiledLayout c b).chunks.length).find? fun i =>
    decide ((compiledLayout c b).chunks[i] ∈ (compiledLayout c b).heads)).map (·.val)

/-- The first run of the chunk number n of a raw block. -/
def firstRun {c : FiniteChartCode} {b : Fin c.blocks} (A : BlockAtom c b) (n : ℕ) : ℕ :=
  (((List.ofFn A.1.1.2.2)[n]?).getD []).headD 0

/-- The value v, shifted into the part number a of r + 1 equal parts of [0,1). -/
def shift (a r : ℕ) (v : ℝ) : ℝ := (((min a r : ℕ) : ℝ) + v) / ((r : ℝ) + 1)

/-- The place which shows the head: first rank without a disk, first coordinate. -/
abbrev showKey : SeedKey := (0,[],0)

end CriticalFK.P2243

namespace CriticalFK.I01

/-- Private tapes of a block. The block which holds the slice beginning at the marked link now shows it: the uniform value v of the
first coordinate at the first rank without a disk becomes (a + v)/(r + 1). The law of the tapes given the raw key does not change; all other coordinates stay. -/
def actualBlockSeeds (c : FiniteChartCode) (b : Fin c.blocks)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) : BlockSeeds := fun i k =>
  let A := actualBlockAtom c b x P m
  match P2243.headSlot c b with
  | none => P2243.plainSeeds c b x P m i k
  | some n => if i = (blockDisks A).length ∧ k = P2243.showKey then
      P2243.shift (P2243.panelHead x) (P2243.firstRun A n) (P2243.plainSeeds c b x P m i k)
    else P2243.plainSeeds c b x P m i k

def actualBlockPair (c : FiniteChartCode) (b : Fin c.blocks)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) (r : LocalReading c b) :
    BlockParameter × BlockPayload :=
  let a := actualBlockAtom c b x P m
  (blockParameter a P,blockPayload a (actualBlockSeeds c b x P m) P r)

def boundedChartMarks (c : FiniteChartCode) (bound : ℕ) (m : MosaicMarks) : Prop :=
  marksHaveShape (mosaicRequests c.key.requests) m ∧ ∀ i ∈ m.2, i ≤ bound

/-- The chart event reads only the marked map: request syntax, incidence type and
the grouping of the pieces. The spatial choice of a chart is a LATER selection
from the embedded input (`RetainedChart`), as on pp. 111 and 126. -/
def finiteChartEvent {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (c : FiniteChartCode) (bound j : ℕ) : Set (Ω × MosaicMarks) :=
  {z | boundedChartMarks c bound z.2 ∧
    c.Realized (p.finite j z.1) (p.scale j) z.2}

def finiteChartMeasure {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (c : FiniteChartCode) (bound j : ℕ) : Measure (Ω × MosaicMarks) :=
  (p.law.prod mosaicMarkLaw).restrict (finiteChartEvent p c bound j)

def stableChartEvent {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (c : FiniteChartCode) (bound : ℕ) : Set (Ω × MosaicMarks) :=
  {z | ∀ᶠ j in atTop, z ∈ finiteChartEvent p c bound j}

/-- The code c is the one which the retention reader assigns for these buffers, and the
retained pieces lie in the private buffers and cover the protected sets, at the limit and
from some size on (pp. 113--114; P552). -/
def RetainedChart {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (buffers : S12.PrivateBuffers B ST1.Sphere) (c : FiniteChartCode)
    (z : Ω × MosaicMarks) : Prop :=
  (limitRetention p buffers z.1 c.key.requests z.2).Complete buffers ∧
  (∀ a, buffers.protection a ⊆
    retentionRegion (limitRetention p buffers z.1 c.key.requests z.2) a) ∧
  ∀ᶠ j in atTop,
    (finiteRetention p buffers j z.1 c.key.requests z.2).Complete buffers ∧
    finiteProtectionCovered p buffers j z.1 c.key.requests z.2 ∧
    retentionGroups p buffers j z.1 c.key.requests z.2 = c.groups

end CriticalFK.I01

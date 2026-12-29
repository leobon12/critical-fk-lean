import CriticalFK.I01DefsBlockAtoms
import CriticalFK.I01DefsDiskQueries
import CriticalFK.S13DefsBlocks

/-! Countable intrinsic raw-block readouts. Whole disks and raw words are
sampled before reading. Terminal disks retain their local labels; jump disks
are ranked by perimeter, with chronological ties. Every continuation of a disk
uses that disk's one private tape. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.I01

/-- The tag distinguishes a terminal from a sweep attachment and records the
local sweep and its operation index. It is converted to time at the readout. -/
abbrev BlockDisk := S13.TaggedDisk × (Bool × ℕ × ℕ)
/-- Path, volume, scalar labels, and one reading of the local reader family. -/
abbrev BlockReadout := S12.SidePath × ℝ≥0∞ × (ℕ → ℝ) × ℝ≥0∞
abbrev BlockPayload := S13.AugmentedPayload BlockReadout
/-- S_b of p.122: the scaled numbers O_b, the retained durations, AND the
increment paths of the retained sweeps. Survival, running minima and the ranks
of designated jumps are functions of these data. -/
abbrev BlockParameter := (ℕ → ℝ) × (ℕ → S12.SidePath)
abbrev BlockSeeds := ℕ → Seeds

/-- Cache the existing product instances at the two payload factors. This
keeps type-class search from unfolding all nine primary-node coordinates
under several additional products; it changes no sigma algebra. -/
instance primaryNodeMeasurable : MeasurableSpace S12.PrimaryNode := inferInstance
instance primaryNodeTopology : TopologicalSpace S12.PrimaryNode := inferInstance
instance primaryInputMeasurable : MeasurableSpace S12.PrimaryInput := inferInstance
instance primaryInputTopology : TopologicalSpace S12.PrimaryInput := inferInstance
instance blockReadoutMeasurable : MeasurableSpace BlockReadout := inferInstance
instance blockPayloadMeasurable : MeasurableSpace BlockPayload :=
  @Prod.instMeasurableSpace (ℕ → BlockReadout) (ℕ → S12.PrimaryInput)
    inferInstance inferInstance
instance blockReadoutTopology : TopologicalSpace BlockReadout := inferInstance
instance blockPayloadTopology : TopologicalSpace BlockPayload :=
  @instTopologicalSpaceProd (ℕ → BlockReadout) (ℕ → S12.PrimaryInput)
    inferInstance inferInstance

/-- Countably many readings of one raw block with its private tape. Theorem 7.17
is about EVERY such family; Lemma 7.20 chooses the local passage readings. -/
abbrev LocalReading (c : FiniteChartCode) (b : Fin c.blocks) :=
  BlockAtom c b × BlockSeeds → ℕ → ℝ≥0∞

/-- One family for every stage; the stage fixes perimeter and cost units. -/
abbrev LocalReaders := (j : ℕ) → (c : FiniteChartCode) → (b : Fin c.blocks) → LocalReading c b

def LocalReaders.Borel (F : LocalReaders) : Prop := ∀ j c b, Measurable (F j c b)

def blockSeedsLaw : Measure BlockSeeds := Measure.infinitePi fun _ => seedsLaw

def blockDisks {c : FiniteChartCode} {b : Fin c.blocks}
    (a : BlockAtom c b) : List BlockDisk :=
  (List.ofFn fun i : Fin (compiledLayout c b).terminals.length =>
    (a.2 i,(false,i.val,0))) ++
  (((List.finRange (compiledLayout c b).sweeps.length).flatMap fun i =>
    List.ofFn fun k : Fin (a.1.1.1.1 i) =>
      ((a.1.1.1.2 i k).2.2,(true,i.val,k.val))).mergeSort
        (fun x y => x.1.1 ≥ y.1.1))

def blockDiskAt {c : FiniteChartCode} {b : Fin c.blocks}
    (a : BlockAtom c b) (i : ℕ) : BlockDisk :=
  (blockDisks a)[i]?.getD (⟨0,S03.pointDisk⟩,(false,0,0))

def blockSweepPath {c : FiniteChartCode} {b : Fin c.blocks}
    (a : BlockAtom c b) (P : ℝ) (s : ℕ) : S12.SidePath :=
  let word := if h : s < (compiledLayout c b).sweeps.length then
      List.ofFn (fun k : Fin (a.1.1.1.1 ⟨s,h⟩) => (a.1.1.1.2 ⟨s,h⟩ k).1)
    else []
  GMCTilings.stepPath (Real.toNNReal (1 / F05.peelingTime P)) fun k =>
    WithLp.toLp 2 ![
      ((word.take k).map (fun z => if z.1 = .left then z.2 else 0)).sum / P,
      ((word.take k).map (fun z => if z.1 = .right then z.2 else 0)).sum / P]

def blockRunPath {c : FiniteChartCode} {b : Fin c.blocks}
    (a : BlockAtom c b) (P : ℝ) (s : ℕ) : S12.SidePath :=
  let runs := if h : s < (compiledLayout c b).chunks.length then
      a.1.1.2.2 ⟨s,h⟩ else []
  GMCTilings.stepPath (Real.toNNReal (1 / P)) fun k =>
    WithLp.toLp 2 ![(min k runs.length : ℝ) / P, ((runs.take k).sum : ℝ) / P]

/-- Only macroscopic coordinates go in S. The square-root discrepancy is
retained separately for the joint density argument. -/
def blockParameter {c : FiniteChartCode} {b : Fin c.blocks}
    (a : BlockAtom c b) (P : ℝ) : BlockParameter :=
  let values := (List.ofFn fun i => (a.1.2 i : ℝ) / P) ++
    (List.ofFn fun i => (a.1.1.1.1 i : ℝ) / F05.peelingTime P) ++
    (List.ofFn fun i => (a.1.1.2.1 i : ℝ) / P)
  (fun i => values[i]?.getD 0, blockSweepPath a P)

def blockDiscrepancy {c : FiniteChartCode} {b : Fin c.blocks}
    (a : BlockAtom c b) (P : ℝ) : ℕ → ℝ := fun i =>
  if h : i < (compiledLayout c b).chunks.length then
    (rawDiscrepancy a.1.1 ⟨i,h⟩ : ℝ) / Real.sqrt P else 0

/-- The scalar companion aligns a ranked attached tree with its raw sweep
time. Areas use the same triangle unit as the primary pair. -/
def blockReadout {c : FiniteChartCode} {b : Fin c.blocks}
    (a : BlockAtom c b) (P : ℝ) (r : ℕ → ℝ≥0∞) (i : ℕ) : BlockReadout :=
  let d := blockDiskAt a i
  ((if i % 2 = 0 then blockSweepPath a P (i/2) else blockRunPath a P (i/2)),
    ENNReal.ofReal (pairAreaUnit P * S03.diskVolume d.1.2), fun j =>
      match j with
      | 0 => if d.2.1 then 1 else 0
      | 1 => d.2.2.1
      | 2 => (d.2.2.2 : ℝ) / F05.peelingTime P
      | 3 => (d.1.1 : ℝ) / P
      | _ => 0, r i)

def blockPayload {c : FiniteChartCode} {b : Fin c.blocks}
    (a : BlockAtom c b) (u : BlockSeeds) (P : ℝ) (r : LocalReading c b) : BlockPayload :=
  (blockReadout a P (r (a,u)),fun q =>
    let d := (blockDiskAt a q.unpair.1).1
    match q.unpair.2 with
    | 0 => diskFreshTree d.2 (u q.unpair.1) P (pairAreaUnit P)
    | j+1 => diskQueryTree d.2 (u q.unpair.1) P (pairAreaUnit P) (diskEntryQuery j))

/-- Fixed explicit D7.14 law, augmented only by independent private tapes.
It is never defined as a posterior of the actual map. -/
def augmentedReferenceLaw (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) :=
  (referenceBlockLaw c b P).prod blockSeedsLaw

def referencePairLaw (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ)
    (r : LocalReading c b) :
    Measure (BlockParameter × BlockPayload) :=
  (augmentedReferenceLaw c b P).map
    (fun z => (blockParameter z.1 P,blockPayload z.1 z.2 P r))

end CriticalFK.I01

import CriticalFK.I01DefsBlockSamples

noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P562
open I01

/-- The original reader, retained here to make the alias diagnosis stable
after the shared definition is repaired. -/
def actualBlockDiskLegacy (c : FiniteChartCode) (b : Fin c.blocks)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) :
    Option (EmbeddedDisk (ST1.representative x.2.1.1.1)) := do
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

def actualBlockSeedsLegacy (c : FiniteChartCode) (b : Fin c.blocks)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) : BlockSeeds := fun i =>
  match actualBlockDiskLegacy c b x P m i with
  | none => fun k => augmentationSeed x.2.1.2
      [Encodable.encode c,b.val,i,k.1.val,Encodable.encode k.2.1] k.2.2
  | some D => match joinedDisk D.filling.2 with
    | none => fun k => augmentationSeed x.2.1.2
        [Encodable.encode c,b.val,i,k.1.val,Encodable.encode k.2.1] k.2.2
    | some J => localizedDiskSeeds x.2.1 D J

/-- A rank outside the actual disk list must receive fresh augmentation. -/
def actualBlockDiskRepaired (c : FiniteChartCode) (b : Fin c.blocks)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) :
    Option (EmbeddedDisk (ST1.representative x.2.1.1.1)) :=
  if (blockDisks (actualBlockAtom c b x P m)).length ≤ i then none
  else actualBlockDiskLegacy c b x P m i

@[simp] theorem actualBlockDiskRepaired_outside (c : FiniteChartCode) (b : Fin c.blocks)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ)
    (hi : (blockDisks (actualBlockAtom c b x P m)).length ≤ i) :
    actualBlockDiskRepaired c b x P m i = none := by
  simp [actualBlockDiskRepaired, hi]

theorem blockDiskAt_outside {c : FiniteChartCode} {b : Fin c.blocks}
    (a : BlockAtom c b) (i : ℕ) (hi : (blockDisks a).length ≤ i) :
    blockDiskAt a i = (⟨0,S03.pointDisk⟩,(false,0,0)) := by
  simp [blockDiskAt, List.getElem?_eq_none hi]

/-- The uncorrected reader sends every unused rank to terminal zero. -/
theorem actualBlockDisk_outside (c : FiniteChartCode) (b : Fin c.blocks)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ)
    (hi : (blockDisks (actualBlockAtom c b x P m)).length ≤ i) :
    actualBlockDiskLegacy c b x P m i = (do
      let t ← (compiledLayout c b).terminals[0]?
      let piece ← (finiteMosaicPieces x P c.key.requests m)[t]?
      piece.terminalCell) := by
  simp [actualBlockDiskLegacy, blockDiskAt_outside _ i hi]

/-- The alias is deterministic, for any two unused ranks with a terminal lookup. -/
theorem actualBlockSeeds_outside_alias (c : FiniteChartCode) (b : Fin c.blocks)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i j : ℕ)
    (hi : (blockDisks (actualBlockAtom c b x P m)).length ≤ i)
    (hj : (blockDisks (actualBlockAtom c b x P m)).length ≤ j)
    (D : EmbeddedDisk (ST1.representative x.2.1.1.1))
    (hd : actualBlockDiskLegacy c b x P m i = some D)
    (J : JoinedDisk D.filling.1 D.filling.2)
    (hJ : joinedDisk D.filling.2 = some J) :
    actualBlockSeedsLegacy c b x P m i = actualBlockSeedsLegacy c b x P m j := by
  have hsame : actualBlockDiskLegacy c b x P m j = some D := by
    rw [actualBlockDisk_outside c b x P m j hj,
      ← actualBlockDisk_outside c b x P m i hi]
    exact hd
  simp [actualBlockSeedsLegacy, hd, hsame, hJ]

/-- The repaired tape reader uses rank-specific augmentation outside the list. -/
def actualBlockSeedsRepaired (c : FiniteChartCode) (b : Fin c.blocks)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) : BlockSeeds := fun i =>
  match actualBlockDiskRepaired c b x P m i with
  | none => fun k => augmentationSeed x.2.1.2
      [Encodable.encode c,b.val,i,k.1.val,Encodable.encode k.2.1] k.2.2
  | some D => match joinedDisk D.filling.2 with
    | none => fun k => augmentationSeed x.2.1.2
        [Encodable.encode c,b.val,i,k.1.val,Encodable.encode k.2.1] k.2.2
    | some J => localizedDiskSeeds x.2.1 D J

end CriticalFK.P562

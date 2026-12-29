import CriticalFK.I01DefsChartCompiler

/-! Actual atoms in the exact finite reference carrier. Sweeps retain their
complete marked steps and attached disks. Designated chunks retain the raw
run word, and terminal disks keep their degree tags. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.I01

/-- The occurrence interpreter supplies exactly the S08 filling associated
with the marked step; it is not replaced by a perimeter or an area. -/
def eventDecoration {n : ℕ+} {M : ST1.Decorated n} (e : PeelEvent M) :
    S08.RawMove × StepDecoration :=
  (S08.forgetStep e.step,(e.step,e.child.filling))

def actualSweep (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (i : ℕ) : List (S08.RawMove × StepDecoration) :=
  (((pieceWithSweep (finiteMosaicPieces x P h m) i).map (·.events)).getD []).map
    eventDecoration

/-- The number of inner bases after each outer base in its physical cyclic
order. Each run consists of its outer base and all following inner bases. -/
def actualChunkRuns (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (i : ℕ) : List ℕ :=
  match pieceWithChunk (finiteMosaicPieces x P h m) i with
  | none => []
  | some p => (List.range p.outerCount).map fun k =>
      ((List.finRange p.panel.length).filter
        (fun j => p.panel.baseIndex j = p.outerStart+k)).length - 1

def actualReferenceRaw (c : FiniteChartCode) (b : Fin c.blocks)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length :=
  let l := compiledLayout c b
  let words := fun i : Fin l.sweeps.length => actualSweep x P c.key.requests m l.sweeps[i]
  (⟨fun i => (words i).length,fun i k => (words i)[k]⟩,
    ⟨fun i => ((pieceWithChunk (finiteMosaicPieces x P c.key.requests m)
        l.chunks[i].val).map (·.outerCount)).getD 0,
      fun i => actualChunkRuns x P c.key.requests m l.chunks[i].val⟩)

abbrev BlockAtom (c : FiniteChartCode) (b : Fin c.blocks) :=
  (ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length ×
    (Fin (c.dim b) → ℤ)) × (Fin (compiledLayout c b).terminals.length → S13.TaggedDisk)

/-- Projected integers are evaluated in the EXACT semantic coordinate system.
E7_1_actual proves agreement with independently observed boundary quantities. -/
def actualBlockAtom (c : FiniteChartCode) (b : Fin c.blocks)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) : BlockAtom c b :=
  ((actualReferenceRaw c b x P m,
    (compiledProgram c).eval (chartCoordinates c.key x P m).Y
      (chartCoordinates c.key x P m).e b),
    fun i => (((finiteMosaicPieces x P c.key.requests m)[(compiledLayout c b).terminals[i]]?).bind
      (·.terminalDisk)).getD ⟨0,S03.pointDisk⟩)

/-- The finite marked law retains counting multiplicity. Admissibility
includes exact mark shape. Finiteness on bounded-rank localizations is a
separate obligation; this measure is not declared a subprobability. -/
def finiteBlockLaw {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (j : ℕ)
    (c : FiniteChartCode) (b : Fin c.blocks) : Measure (BlockAtom c b) :=
  ((p.law.prod mosaicMarkLaw).restrict
    {z | c.Realized (p.finite j z.1) (p.scale j) z.2}).map
      (fun z => actualBlockAtom c b (p.finite j z.1) (p.scale j) z.2)

/-- Reference atom, before any observation or legal-assembly localization. -/
def referenceBlockLaw (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) :
    Measure (BlockAtom c b) := chartReferenceLaw c b P

@[simp] theorem eventDecoration_move {n : ℕ+} {M : ST1.Decorated n}
    (e : PeelEvent M) : (eventDecoration e).1 = S08.forgetStep (eventDecoration e).2.1 := rfl

theorem actualBlockAtom_completion (c : FiniteChartCode) (b : Fin c.blocks)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    (actualBlockAtom c b x P m).1.2 =
      (compiledProgram c).eval (chartCoordinates c.key x P m).Y
        (chartCoordinates c.key x P m).e b := rfl

end CriticalFK.I01

import CriticalFK.I01DefsBlockExtraction
import CriticalFK.S12DefsProjections

/-! The ACTUAL countable chart library as the record of S12's lattice
statements. An index is a chart code with a rank bound; its law is the actual
limiting marked law of the common extraction, on the space (sample, marks),
restricted to the marks for which the buffers select this grouping.
The matrix of a chart is `compiledProgram`; it does not depend on the sample. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.I01

def emptyChart : FiniteChartCode := ⟨⟨0,[]⟩,[],[],[],[]⟩

/-- Chart code and rank bound number h of the countable library. -/
def chartIndex (h : ℕ) : FiniteChartCode × ℕ := (Encodable.decode h).getD (emptyChart,0)

/-- The library contains only charts whose symbolic rows are correct on every
realization. `FiniteChartCompilation` says that these charts have positive mass
almost surely, so this restriction loses no typical input. -/
def compiledChartLaw {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (buffers : S12.PrivateBuffers B ST1.Sphere) (h : ℕ) : Measure (Ω × MosaicMarks) :=
  if (chartIndex h).1.Compilable then
    (limitChartMeasure p (chartIndex h).1 (chartIndex h).2).restrict
      {z | (chartIndex h).1.Absorbs ∧ RetainedChart p buffers (chartIndex h).1 z} else 0

def SlotRowQuery.isRetainedCoordinate : SlotRowQuery → Bool
  | .outer _ | .left _ | .right _ => true
  | _ => false

/-- The rows n_r and d_r of a block, in the fixed row order. -/
def firstPositions (c : FiniteChartCode) (b : Fin c.blocks) : List (Fin (c.dim b)) :=
  (List.finRange (c.dim b)).filter fun i => c.rows[b][i].isRetainedCoordinate

/-- Data-only record for the paired atoms (U7.11a) and the weighted slots
(U7.12a) of the paper's proof. No later statement looks at these data, only at
the lattice, so the closed statements ask for their EXISTENCE. -/
structure ChartAtoms (Ω : Type) where
  arcs : (h : ℕ) → Ω × MosaicMarks →
    Fin (chartIndex h).1.key.schema.first.length → List S12.CountingArc
  generic : ℕ → Ω × MosaicMarks → Set S12.PairedAtom
  slotCount : ℕ → Ω × MosaicMarks → ℕ → ℕ
  slots : (h : ℕ) → (z : Ω × MosaicMarks) → (n : ℕ) → Fin (chartIndex h).1.blocks →
    S12.WeightedSlotData (chartIndex h).1.key.schema.first.length
      (chartIndex h).1.key.schema.chunks (slotCount h z n)

def noAtoms (Ω : Type) : ChartAtoms Ω :=
  ⟨fun _ _ _ => [], fun _ _ => ∅, fun _ _ _ => 0, fun _ _ _ _ => ⟨fun _ => [], fun _ => [], ∅, ∅⟩⟩

/-- Adapter to the owner's record. The finite history shown to the reader is the
one of the first stage; it is not used by a lattice statement. -/
def chartProjections {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (buffers : S12.PrivateBuffers B ST1.Sphere) (A : ChartAtoms Ω) :
    S12.ProjectionExperiment (Ω × MosaicMarks) where
  law := compiledChartLaw p buffers
  d h := (chartIndex h).1.key.schema.first.length
  r h := (chartIndex h).1.key.schema.chunks
  patches h := (chartIndex h).1.blocks
  dim h := (chartIndex h).1.dim
  firstRows h b := (firstPositions (chartIndex h).1 b).length
  firstProjection h _ b := LinearMap.funLeft ℤ ℤ (fun i => (firstPositions (chartIndex h).1 b)[i])
  program h _ := compiledProgram (chartIndex h).1
  history h z := finiteMosaic (p.finite 0 z.1) (p.scale 0) (chartIndex h).1.key.requests z.2
  arcs := A.arcs
  generic := A.generic
  slotCount := A.slotCount
  slots := A.slots

/-- The lattice of one block of one chart, without any probability. -/
def blockLattice (c : FiniteChartCode) (b : Fin c.blocks) :=
  (compiledProgram c).compile.lattice b

theorem chartIndex_surjective (c : FiniteChartCode) (bound : ℕ) :
    ∃ h, chartIndex h = (c,bound) := ⟨Encodable.encode (c,bound), by simp [chartIndex]⟩

theorem compiledChartLaw_of {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (buffers : S12.PrivateBuffers B ST1.Sphere) (h : ℕ)
    (hc : (chartIndex h).1.Compilable) : compiledChartLaw p buffers h =
      (limitChartMeasure p (chartIndex h).1 (chartIndex h).2).restrict
        {z | (chartIndex h).1.Absorbs ∧ RetainedChart p buffers (chartIndex h).1 z} := ite_eq_left hc

theorem chartProjections_projection {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (buffers : S12.PrivateBuffers B ST1.Sphere) (A : ChartAtoms Ω)
    (h : ℕ) (z : Ω × MosaicMarks) :
    (chartProjections p buffers A).projection h z = (compiledProgram (chartIndex h).1).compile := rfl

end CriticalFK.I01

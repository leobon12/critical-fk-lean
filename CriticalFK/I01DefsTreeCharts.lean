import CriticalFK.I01DefsProjections
import CriticalFK.I01StandardPaths
import CriticalFK.S13StatementsVersions

/-! The actual chart experiment of Section 7.3 (record `S13.ChartExperiment`).
X = outside data (S, entry modes, nuisance trees), Y = (tree, chart axes),
U = whole block payload, G = actual continuation trees of one block. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01

instance blockReadout_standard : StandardBorelSpace BlockReadout := inferInstance
instance blockPayload_standard : StandardBorelSpace BlockPayload :=
  inferInstance
instance blockPayload_nonempty : Nonempty BlockPayload :=
  ⟨(fun _ => (stepWordPath 0 [],0,(fun _ => 0),0),fun _ => S12.emptyPrimary)⟩
instance entryMode_standard : StandardBorelSpace EntryMode := inferInstance
instance chartScales_standard : StandardBorelSpace ChartScales := inferInstance

abbrev TreeArray := ℕ → S12.PrimaryInput

/-- The whole outside data: axes, block modes (by block number), nuisance modes
and nuisance trees. The type does not depend on the chart. -/
abbrev OutsideData := ChartScales × (ℕ → ℕ → EntryMode) × (ℕ → EntryMode) × TreeArray

/-- (T, chart) of Theorem 7.17. The chart is seen through its axes. -/
abbrev ChartInput := S12.PrimaryInput × ChartScales

instance outsideData_standard : StandardBorelSpace OutsideData :=
  inferInstance

def outsideOf (c : FiniteChartCode) (z : ChartCut c) : OutsideData :=
  (z.1, (fun b => if h : b < c.blocks then z.2.1 (some ⟨b,h⟩) else fun _ => freshMode),
    z.2.1 none, z.2.2 none)

/-- The Borel maps of Lemma 7.15: the projection g_b, the reconstruction of
(T, chart), and the reading of a given (T, chart). Data only; `IsChartReaders`
says what they do and `L7_15_readers` that they exist. -/
structure ChartReaders where
  project : (c : FiniteChartCode) → Fin c.blocks → BlockPayload × (ℕ → EntryMode) → TreeArray
  reconstruct : (c : FiniteChartCode) → OutsideData × (Fin c.blocks → TreeArray) → ChartInput
  read : (c : FiniteChartCode) → ChartInput → OutsideData × (Fin c.blocks → TreeArray)

/-- Charts whose exact lattice splits over the blocks, with free retained
coordinates and remote columns in the lattice. No piece stands twice in a group.
These are properties of the code alone; Lemma 7.11 proves them for every code of
positive retained mass. -/
def FiniteChartCode.Separable (c : FiniteChartCode) : Prop :=
  c.Compilable ∧ F07.SplitImage (compiledProgram c).compile.M ∧
  (((∀ b (z : F07.IntVec (firstPositions c b).length), ∃ y : F07.IntVec c.key.schema.first.length,
    (LinearMap.funLeft ℤ ℤ (fun i => (firstPositions c b)[i]))
      ((compiledProgram c).compile.M y b) = z) ∧ ∀ g ∈ c.groups, g.Nodup) ∧
   ∀ (b b' : Fin c.blocks) (i : ℕ), SlotRowQuery.terminal i ∈ c.rows[b] →
    SlotRowQuery.terminal i ∈ c.rows[b'] → b = b') ∧
  ∀ b a, a ∉ c.localChunks b →
    (compiledProgram c).compile.column a b ∈ (compiledProgram c).compile.lattice b

/-- A positive-size nuisance terminal or sweep is left outside all blocks, as
required for exact-size conditioning on p.126. Stable chart validity supplies
its positive limiting perimeter or duration. -/
def FiniteChartCode.HasReservoir (c : FiniteChartCode) : Prop :=
  ∃ i q, (mosaicRequests c.key.requests)[i]? = some q ∧
    (∀ g ∈ c.groups, i ∉ g) ∧
    (q.isSweep = true ∨ retainedTerminal c.key.requests i = true)

/-- What the readers do, on the actual limits of one common extraction. The
first line identifies S_b, computed from the axes, with the block's parameter. -/
def IsChartReaders {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (L : BlockLimits Ω)
    (R : ChartReaders) : Prop :=
  ∀ c : FiniteChartCode, c.Separable → (∀ b, Measurable (scaleParameter c b)) ∧
    (∀ b, Measurable (R.project c b)) ∧ Measurable (R.reconstruct c) ∧ Measurable (R.read c) ∧
    ∀ bound, ∀ᵐ z ∂limitChartMeasure p c bound,
      let trees := fun b => (L.cut c z).2.2 (some b)
      let input := ((p.limit z.1).tree, (L.cut c z).1)
      (∀ b, (L.actual c b z).1 = scaleParameter c b (L.cut c z).1) ∧
      (∀ b, R.project c b ((L.actual c b z).2, (L.cut c z).2.1 (some b)) = trees b) ∧
      R.reconstruct c (outsideOf c (L.cut c z), trees) = input ∧
      R.read c input = (outsideOf c (L.cut c z), trees)

/-- The outside data and all payloads of one marked chart. -/
def chartActual {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (L : BlockLimits Ω)
    (c : FiniteChartCode) (bound : ℕ) : Measure (OutsideData × (Fin c.blocks → BlockPayload)) :=
  (limitChartMeasure p c bound).map fun z =>
    (outsideOf c (L.cut c z), fun b => (L.actual c b z).2)

/-- The record of S13. Its reference laws are the limits of the explicit
independent sampler of the SAME extraction. The tree is written as the
reconstruction from (X,G); `IsChartReaders` says that this is the actual T. -/
def chartExperiment {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (L : BlockLimits Ω)
    (R : ChartReaders) (c : FiniteChartCode) (bound : ℕ) :
    S13.ChartExperiment c.blocks OutsideData ChartInput BlockParameter BlockPayload
      (ℕ → EntryMode) TreeArray where
  reference := L.reference c
  actual := chartActual p L c bound
  parameter b x := scaleParameter c b x.1
  entry b x := x.2.1 b
  project := R.project c
  treeChart z := R.reconstruct c (z.1, fun b => R.project c b (z.2 b, z.1.2.1 b))
  reconstruct := R.reconstruct c
  read := R.read c

/-- The countable local types of one extraction: a block of a chart code. -/
abbrev LocalChartType := Σ c : FiniteChartCode, Fin c.blocks

/-- The law which Theorem 7.17 is about: (T, chart) with all payloads. -/
def treeChartLaw {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (L : BlockLimits Ω)
    (c : FiniteChartCode) (bound : ℕ) : Measure (ChartInput × (Fin c.blocks → BlockPayload)) :=
  (limitChartMeasure p c bound).map fun z =>
    (((p.limit z.1).tree, (L.cut c z).1), fun b => (L.actual c b z).2)

end CriticalFK.I01

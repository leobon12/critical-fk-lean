import CriticalFK.S12DefsRetention

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S12

/-- Interface to actual raw map realizations of one fixed finite history.
`Macro` carries the joint J1/Euclidean/upper-comparison topology. `Raw` retains
the internal flags, oriented incidences, interleavings and running minima.
The readout functional is the full countable inner observation array. -/
structure LocalReadoutExperiment (Ω Realization Macro Raw X : Type*)
    [MeasurableSpace Ω] (d r B : ℕ) (dim : Fin B → ℕ) where
  law : Measure Ω
  /-- Countable key of the finite instruction/case history, chosen from the
  primary/embedded input and neutral marks, with no microscopic cost input. -/
  historyIndex : Ω → ℕ
  program : Ω → ProjectionProgram d r B dim
  raw : Realization → Raw
  Y : Realization → CriticalFK.F07.IntVec d
  discrepancy : Realization → CriticalFK.F07.IntVec r
  scale : Realization → ℝ
  macroscopic : Realization → Macro
  limit : Ω → Macro
  admissible : Set Realization
  readout : Realization → Fin B → ℕ → ℝ≥0∞
  /-- Actual retained sizes, terminal perimeters and transported indices,
  extracted from the exact cyclic-slot realization before symbolic compilation. -/
  actualParameters : Ω → Realization → (b : Fin B) → CriticalFK.F07.IntVec (dim b)
  cases : Ω → Fin B → List (ViableCase d r X)
  buffers : PrivateBuffers B X

def ExactProjection {Ω R C Raw X : Type*} [MeasurableSpace Ω]
    {d r B : ℕ} {dim : Fin B → ℕ}
    (e : LocalReadoutExperiment Ω R C Raw X d r B dim) : Prop :=
  ∀ᵐ ω ∂e.law, ∀ realization ∈ e.admissible,
    e.actualParameters ω realization =
      (e.program ω).eval (e.Y realization) (e.discrepancy realization)

def RawDetermination {Ω R C Raw X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace C] [MeasurableSpace Raw]
    {d r B : ℕ} {dim : Fin B → ℕ}
    (e : LocalReadoutExperiment Ω R C Raw X d r B dim) : Prop :=
  ∃ read : ℕ × (Raw × ((b : Fin B) → CriticalFK.F07.IntVec (dim b))) →
      Fin B → ℕ → ℝ≥0∞,
    Measurable read ∧ Measurable e.historyIndex ∧
    ∀ᵐ ω ∂e.law, ∀ seq : ℕ → R,
      (∀ n, seq n ∈ e.admissible) →
      Tendsto (fun n => e.scale (seq n)) atTop atTop →
      Tendsto (fun n => e.macroscopic (seq n)) atTop (𝓝 (e.limit ω)) →
      ∀ᶠ n in atTop, read (e.historyIndex ω, e.raw (seq n),
        (e.program ω).eval (e.Y (seq n)) (e.discrepancy (seq n))) = e.readout (seq n)

def ClosedCasesLocal {d r X} (cases : List (ViableCase d r X)) (V : Set X) : Prop :=
  ∀ c ∈ cases, (closedViable c.lo c.hi c.tests).Nonempty →
    c.kept = true ∧
    (∀ u ∈ closedViable c.lo c.hi c.tests, c.sourcePoint u = c.transportedPoint u) ∧
    c.Local V ∧ c.ArcAccounting

example {d r X} (V : Set X) : ClosedCasesLocal ([] : List (ViableCase d r X)) V := by
  simp [ClosedCasesLocal]

end CriticalFK.S12

import CriticalFK.S12DefsReadouts

noncomputable section
open MeasureTheory Filter Set CriticalFK.F07
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S12

/-- U7.8a, p.114. On a fixed orientation/lift, the exact index reaches the
sweep iff all preceding tests and the affine-anchor/raw-minimum inequality hold.
The raw minimum is not a smooth first-scale parameter.
from: D7.7, U7.6a. -/
def U7_8a {d r : ℕ} (c : SweepComparison d r) : Prop :=
  ∀ (u : ℤ) (Y : IntVec d) (e : IntVec r),
    c.reaches u Y e ↔ c.preceding u Y e ∧
      minimumTest c.translation c.strict Y e u c.rawMinimum

/-- U7.9a, pp.115–116. Closed viable prefixes retain every binding threshold
and consumer translation; physical labels persist even at singleton endpoints,
and the signed source/consumer/anchor arcs lie in the private buffer.
`cases` lists binding/consumer cases; strict pass/fail bits are separate.
from: D7.7, U7.6a, P5.3, P5.16, L7.6. -/
def U7_9a {Ω R C Raw X : Type*} [MeasurableSpace Ω]
    {d r B : ℕ} {dim : Fin B → ℕ}
    (e : LocalReadoutExperiment Ω R C Raw X d r B dim) : Prop :=
  ∀ᵐ ω ∂e.law, ∀ b, ClosedCasesLocal (e.cases ω b) (e.buffers.buffer b)

/-- U7.9b, p.116. Exact consumed-slot equivalence and a full protected star
recover every local vertex equivalence. The statement is general in occurrence
relations and retains loops, repeated vertices and pinched/empty attachments.
Primal paths and flag curves therefore use the actual original incidences.
from: U7.6a, U7.9a, P5.16. -/
def U7_9b : Prop :=
  ∀ (Flag : Type*) (a : IncidenceAssembly Flag),
    a.Exact → a.FullStars → ∀ x ∈ a.inner, ∀ y,
      a.whole x y ↔ a.local x y

/-- P7.9 factorization part, pp.114–116. One measurable decoder from retained
raw pieces and integer rows works eventually along EVERY convergent valid
realization of the fixed chart. Its eventual index may depend on the sequence.
from: L7.6, U7.6a, U7.8a, U7.9a, U7.9b. -/
def P7_9_readouts {Ω R C Raw X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace C] [MeasurableSpace Raw] {d r B : ℕ} {dim : Fin B → ℕ}
    (e : LocalReadoutExperiment Ω R C Raw X d r B dim) : Prop := RawDetermination e

/-- P7.9, pp.114–116. Exact local determination and local closed-prefix
accounting, with no automatic microscopic attachment at a limiting equality.
from: P7.9-readouts, U7.9a, U7.9b. -/
def P7_9 {Ω R C Raw X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace C] [MeasurableSpace Raw] {d r B : ℕ} {dim : Fin B → ℕ}
    (e : LocalReadoutExperiment Ω R C Raw X d r B dim) : Prop :=
  P7_9_readouts e ∧ U7_9a e

/-- D7.10, p.116. O contains retained n_r,d_r, every required translation or
threshold, and every retained terminal perimeter, in the specified local order.
`required` is extracted from the retained pieces and exact cases, including
strictly local untested chunks; it is not a freely selected subset of rows.
from: D7.7, P7.9. -/
def D7_10 {d r B : ℕ} {dim : Fin B → ℕ}
    (p : ProjectionProgram d r B dim) (required : Fin B → Set LocalRowKind) : Prop :=
  ∀ b kind, kind ∈ required b → ∃ i, p.kind b i = kind

/-- E7.1, p.116. Exact unscaled O=MY+Ce+c for every fixed finite affine
slot program, on the whole ambient integer lattice. Admissibility stays separate.
The program constructors encode signed interval counts and fixed unit defects.
from: D7.10, U7.6a, U7.9a. -/
def E7_1 : Prop :=
  ∀ (d r B : ℕ) (dim : Fin B → ℕ) (p : ProjectionProgram d r B dim)
    (Y : IntVec d) (e : IntVec r),
    p.eval Y e = p.compile.M Y + p.compile.C e + p.compile.c

end CriticalFK.S12

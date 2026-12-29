import CriticalFK.S12DefsCoordinates
import CriticalFK.S12DefsMosaics
import CriticalFK.S12DefsObservations

/-! Symbolic affine companion to the exact S08 slot interpreter. No minima,
floor functions, branch decisions or passage costs are expression constructors. -/
noncomputable section
open CriticalFK.F07
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.S12

inductive SlotExpression (d r : ℕ) where
  | first (i : Fin d)
  | discrepancy (i : Fin r)
  | unit (z : ℤ)
  | add (a b : SlotExpression d r)
  | neg (a : SlotExpression d r)

def SlotExpression.eval {d r} (Y : IntVec d) (e : IntVec r) : SlotExpression d r → ℤ
  | .first i => Y i
  | .discrepancy i => e i
  | .unit z => z
  | .add a b => a.eval Y e + b.eval Y e
  | .neg a => -a.eval Y e

def SlotExpression.compile {d r} : SlotExpression d r → IntegerRow d r
  | .first i => ⟨LinearMap.proj i, 0, 0⟩
  | .discrepancy i => ⟨0, LinearMap.proj i, 0⟩
  | .unit z => ⟨0, 0, z⟩
  | .add a b => ⟨a.compile.first + b.compile.first,
      a.compile.discrepancy + b.compile.discrepancy, a.compile.constant + b.compile.constant⟩
  | .neg a => ⟨-a.compile.first, -a.compile.discrepancy, -a.compile.constant⟩

structure ProjectionProgram (d r B : ℕ) (dim : Fin B → ℕ) where
  row : (b : Fin B) → Fin (dim b) → SlotExpression d r
  kind : (b : Fin B) → Fin (dim b) → LocalRowKind
  localColumns : Fin B → Finset (Fin r)
  complexity : Fin B → ℕ

def ProjectionProgram.compile {d r B dim} (p : ProjectionProgram d r B dim) :
    LocalProjection d r B dim where
  M := LinearMap.pi (fun b => LinearMap.pi (fun i => (p.row b i).compile.first))
  C := LinearMap.pi (fun b => LinearMap.pi (fun i => (p.row b i).compile.discrepancy))
  c := fun b i => (p.row b i).compile.constant
  rowKind := p.kind
  localColumns := p.localColumns
  complexity := p.complexity

def ProjectionProgram.eval {d r B dim} (p : ProjectionProgram d r B dim)
    (Y : IntVec d) (e : IntVec r) : (b : Fin B) → IntVec (dim b) :=
  fun b i => (p.row b i).eval Y e

/-- An atom counts the SAME point on both primitive-circle copies. -/
structure PairedAtom where
  circle : ℕ
  position : ℝ

structure CountingArc where
  circle : ℕ
  lo : ℝ
  hi : ℝ
  weight : ℤ

def CountingArc.count (a : CountingArc) (p : PairedAtom) : ℤ :=
  if p.circle = a.circle ∧ a.lo < p.position ∧ p.position < a.hi then a.weight else 0

def atomVector {d : ℕ} (arcs : Fin d → List CountingArc) (a : PairedAtom) : IntVec d :=
  fun i => ((arcs i).map (fun arc => arc.count a)).sum

/-- Signed actual-slot counts; opposite glued sides need not have equal weights. -/
def weightedCount {s : ℕ} (slots : List (ℤ × Fin s)) (w : IntVec s) : ℤ :=
  (slots.map (fun q => q.1 * w q.2)).sum

structure WeightedSlotData (d r s : ℕ) where
  first : Fin d → List (ℤ × Fin s)
  discrepancy : Fin r → List (ℤ × Fin s)
  mandatory : Finset (Fin s)
  localSlots : Finset (Fin s)

def WeightedSlotData.Y {d r s} (a : WeightedSlotData d r s) (w : IntVec s) : IntVec d :=
  fun i => weightedCount (a.first i) w
def WeightedSlotData.e {d r s} (a : WeightedSlotData d r s) (w : IntVec s) : IntVec r :=
  fun i => weightedCount (a.discrepancy i) w
def WeightedSlotData.localVariation {d r s} (a : WeightedSlotData d r s)
    (w : IntVec s) : ℕ := ∑ i ∈ a.localSlots, (w i).natAbs

/-- All geometric statements are indexed by this data-only interface to the
actual countable chart library. `law h` is its actual restricted marking/counting
law, not an independent reference law. No span/locality/bound is assumed here. -/
structure ProjectionExperiment (Ω : Type*) [MeasurableSpace Ω] where
  law : ℕ → Measure Ω
  d : ℕ → ℕ
  r : ℕ → ℕ
  patches : ℕ → ℕ
  dim : (h : ℕ) → Fin (patches h) → ℕ
  firstRows : (h : ℕ) → Fin (patches h) → ℕ
  firstProjection : (h : ℕ) → Ω → (b : Fin (patches h)) →
    IntVec (dim h b) →ₗ[ℤ] IntVec (firstRows h b)
  program : (h : ℕ) → Ω → ProjectionProgram (d h) (r h) (patches h) (dim h)
  history : ℕ → Ω → Mosaic
  arcs : (h : ℕ) → Ω → Fin (d h) → List CountingArc
  generic : ℕ → Ω → Set PairedAtom
  slotCount : ℕ → Ω → ℕ → ℕ
  slots : (h : ℕ) → (ω : Ω) → (n : ℕ) → (b : Fin (patches h)) →
    WeightedSlotData (d h) (r h) (slotCount h ω n)

def ProjectionExperiment.projection {Ω} [MeasurableSpace Ω]
    (e : ProjectionExperiment Ω) (h : ℕ) (ω : Ω) := (e.program h ω).compile

def ProjectionExperiment.generators {Ω} [MeasurableSpace Ω]
    (e : ProjectionExperiment Ω) (h : ℕ) (ω : Ω) : Set (IntVec (e.d h)) :=
  atomVector (e.arcs h ω) '' e.generic h ω

example (z : ℤ) (Y : IntVec 0) (e : IntVec 0) :
    (SlotExpression.unit z : SlotExpression 0 0).eval Y e = z := rfl
example (a : CountingArc) (p : PairedAtom) (h : p.circle ≠ a.circle) : a.count p = 0 := by
  simp [CountingArc.count, h]
example {s : ℕ} (w : IntVec s) : weightedCount [] w = 0 := rfl
example {d : ℕ} (a : PairedAtom) : atomVector (fun _ : Fin d => []) a = 0 := rfl

end CriticalFK.S12

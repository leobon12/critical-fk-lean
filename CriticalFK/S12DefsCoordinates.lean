import CriticalFK.F07Defs
import Mathlib.Data.Real.Basic

/-! §7.2–7.3, pp.112–119. Unscaled integer coordinates. None of the
geometric generation, locality, or boundedness conclusions is a structure field. -/
noncomputable section
namespace CriticalFK.S12
open CriticalFK.F07

/-- A fresh mark occurs once, at creation; inherited marks are computed. -/
inductive CoordinateKey where
  | outer (chunk : ℕ)
  | bridge (event : ℕ)
  | freshMark (birth mark : ℕ)
  | sweepLeft (sweep : ℕ)
  | sweepRight (sweep : ℕ)
  deriving DecidableEq, Repr

structure CoordinateSchema where
  first : List CoordinateKey
  chunks : ℕ
  sweeps : ℕ
  deriving Repr

structure SlotCoordinates (s : CoordinateSchema) where
  Y : IntVec s.first.length
  e : IntVec s.chunks
  elapsed : Fin s.sweeps → ℕ

/-- Inner count, including zero runs; no equality of circumferences is imposed. -/
def innerCount (outer discrepancy : ℤ) : ℤ := outer + discrepancy

structure IntegerRow (d r : ℕ) where
  first : IntVec d →ₗ[ℤ] ℤ
  discrepancy : IntVec r →ₗ[ℤ] ℤ
  constant : ℤ

def IntegerRow.eval {d r} (a : IntegerRow d r) (Y : IntVec d) (e : IntVec r) : ℤ :=
  a.first Y + a.discrepancy e + a.constant

def IntegerRow.zero (d r : ℕ) : IntegerRow d r := ⟨0, 0, 0⟩

/-- Leading perimeter-scale value; unit constants and e/P vanish only in
this macroscopic accounting readout, never in `eval` or in exact gluing. -/
def IntegerRow.macroscopic {d r} (a : IntegerRow d r) (Y : Fin d → ℝ) : ℝ :=
  ∑ i, (a.first (Pi.single i 1) : ℝ) * Y i

/-- The minimum remains a raw-word value. Strictness is an instruction bit. -/
def minimumTest {d r} (a : IntegerRow d r) (strict : Bool)
    (Y : IntVec d) (e : IntVec r) (u minimum : ℤ) : Prop :=
  if strict then u + a.eval Y e < minimum else u + a.eval Y e ≤ minimum

/-- The closed prefix includes singleton intervals. Wrap lifts are fixed first. -/
def closedViable (lo hi : ℝ) (tests : List (ℝ × ℝ)) : Set ℝ :=
  {u | lo ≤ u ∧ u ≤ hi ∧ ∀ t ∈ tests, t.1 * u ≤ t.2}

inductive LocalRowKind where
  | outerSize (chunk : ℕ)
  | sweepLeft (sweep : ℕ)
  | sweepRight (sweep : ℕ)
  | terminalSize (terminal : ℕ)
  | translation (interface consumer : ℕ)
  | threshold (interface operation : ℕ)
  deriving DecidableEq, Repr

/-- A matrix is attached to a fixed instruction history, never across branches. -/
structure LocalProjection (d r B : ℕ) (dim : Fin B → ℕ) where
  M : IntVec d →ₗ[ℤ] ((b : Fin B) → IntVec (dim b))
  C : IntVec r →ₗ[ℤ] ((b : Fin B) → IntVec (dim b))
  c : (b : Fin B) → IntVec (dim b)
  rowKind : (b : Fin B) → Fin (dim b) → LocalRowKind
  localColumns : Fin B → Finset (Fin r)
  complexity : Fin B → ℕ

def LocalProjection.eval {d r B dim} (p : LocalProjection d r B dim)
    (Y : IntVec d) (e : IntVec r) := p.M Y + p.C e + p.c

def LocalProjection.lattice {d r B dim} (p : LocalProjection d r B dim) (b : Fin B) :=
  LinearMap.range (patchMap p.M b)

def LocalProjection.column {d r B dim} (p : LocalProjection d r B dim) (a : Fin r) :=
  p.C (Pi.single a 1)

/-- Exact quotient class, not saturation or real span. -/
def LocalProjection.typeAt {d r B dim} (p : LocalProjection d r B dim)
    (b : Fin B) (k : ℕ) (columns : Fin k → Fin r) : LocalType (dim b) k :=
  localType (p.lattice b) (fun a => p.column (columns a) b) (p.c b)

def LocalProjection.zero (d r B : ℕ) (dim : Fin B → ℕ) : LocalProjection d r B dim :=
  ⟨0, 0, 0, fun _ _ => .terminalSize 0, fun _ => ∅, fun _ => 0⟩

example : innerCount 3 (-3) = 0 := rfl
example (d r) (Y : IntVec d) (e : IntVec r) :
    (IntegerRow.zero d r).eval Y e = 0 := by simp [IntegerRow.eval, IntegerRow.zero]
example : (0 : ℝ) ∈ closedViable 0 0 [] := by simp [closedViable]
example : closedViable 1 0 [] = ∅ := by
  ext u
  simp only [closedViable, Set.mem_setOf_eq, List.not_mem_nil, false_implies,
    implies_true, and_true, Set.mem_empty_iff_false, iff_false, not_and]
  intro h h'
  exact (not_le_of_gt (by norm_num : (0 : ℝ) < 1)) (h.trans h')
example (d r B dim) (Y : IntVec d) (e : IntVec r) :
    (LocalProjection.zero d r B dim).eval Y e = 0 := by
  simp [LocalProjection.eval, LocalProjection.zero]

end CriticalFK.S12

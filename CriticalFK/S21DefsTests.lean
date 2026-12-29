import CriticalFK.S21DefsGraph
import CriticalFK.F10Definitions
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Finite cylinder tests, last-large-move representatives, and auxiliary
charge specifications. Paths below are arguments, not a second definition of
the S08/S19 exploration or its law. -/
noncomputable section
open scoped BigOperators ENNReal
namespace CriticalFK.S21

structure Bit where
  coordinate : Fin 2
  forward : Bool
  deriving Fintype, DecidableEq, Inhabited
def Bit.sign (b : Bit) : ℤ := if b.forward then 1 else -1

/-- Outward coordinates are already `h,-b`; no coordinate is updated twice. -/
def PositiveBit (X : ℤ → Fin 2 → ℤ) (t : ℤ) (b : Bit)
    (inner outer allowance : ℝ) : Prop :=
  ∀ u : ℤ, inner ≤ (u : ℝ) → (u : ℝ) ≤ outer →
    -(allowance) ≤ (X (t + b.sign * u) b.coordinate : ℝ) - X t b.coordinate
def Singularity (X : ℤ → Fin 2 → ℤ) (t : ℤ) (inner height : ℝ)
    (forwardOnly : Bool := false) : Prop :=
  ∃ (u : ℤ) (c : Fin 2), |(u : ℝ)| ≤ inner ∧
    (forwardOnly = true → 0 ≤ u) ∧ height ≤ |(X (t + u) c : ℝ) - X t c|
/-- The height of an endpoint. The stored coordinates are `h` and `-b`, so
the height of the lower endpoint is minus the stored coordinate. -/
def endpointHeight (X : ℤ → Fin 2 → ℤ) (t : ℤ) (a : Fin 2) : ℤ :=
  if a = 0 then X t a else -X t a
/-- L11.1(ii): the HEIGHTS of the two endpoints agree up to the allowance, and
between the two times the upper end stays above and the lower end below this
height, up to the allowance. Same text as `S20.EndpointNearLink`. -/
def NearLink (X : ℤ → Fin 2 → ℤ) (t q : ℤ) (a b : Fin 2)
    (separation allowance : ℝ) : Prop :=
  separation < |(q : ℝ) - t| ∧
  |(endpointHeight X t a : ℝ) - endpointHeight X q b| ≤ allowance ∧
  ∀ u : ℤ, min t q ≤ u → u ≤ max t q →
    (endpointHeight X t a : ℝ) - allowance ≤ X u 0 ∧
    -(endpointHeight X t a : ℝ) - allowance ≤ X u 1

def moveSize (X : ℤ → Fin 2 → ℤ) (k : ℤ) : ℝ :=
  max |(X (k + 1) 0 : ℝ) - X k 0| |(X (k + 1) 1 : ℝ) - X k 1|
def representative (X : ℤ → Fin 2 → ℤ) (a q : ℤ) (P : ℝ) : ℤ := by
  classical
  let S := ((Finset.Ico a q).filter fun k => P < moveSize X k).image (fun k => k + 1)
  exact if h : S.Nonempty then S.max' h else a
def erasedPosition (X : ℤ → Fin 2 → ℤ) (a t : ℤ) (P : ℝ) (c : Fin 2) : ℤ :=
  ∑ k ∈ Finset.Ico a t, if moveSize X k ≤ P then X (k + 1) c - X k c else 0
def erasedRange (X : ℤ → Fin 2 → ℤ) (a b : ℤ) (P : ℝ) : ℝ :=
  (((Finset.Icc a b).product (Finset.Icc a b)).sup fun uv =>
    (Finset.univ : Finset (Fin 2)).sup fun c =>
      (erasedPosition X a uv.1 P c - erasedPosition X a uv.2 P c).natAbs : ℕ)
def erasureSize (X : ℤ → Fin 2 → ℤ) (a b : ℤ) (P : ℝ) : ℝ :=
  erasedRange X a b P / P
def erasureBin (G : ℝ) : ℕ := ⌈Real.log (1 + G)⌉₊
def rowTolerance (C P L : ℝ) (D : ℕ) : ℝ :=
  C * P * (Real.exp (Real.sqrt L) + Real.exp D)

inductive AuxiliaryKind | obstruction | origin
  deriving DecidableEq, Inhabited

instance : Fintype AuxiliaryKind :=
  ⟨{.obstruction, .origin}, by intro x; cases x <;> simp⟩

/-- A finite seed/path index; the filling is recovered by the aperture rule
from main history, so it is deliberately not a freely enumerated field. -/
structure AuxiliaryTag (d : ℕ) where
  seed : Fin (2 * d)
  path : Fin (2 * d + 1)
  side : Fin 2
  kind : AuxiliaryKind
  originBit : Bit
  originSingular : Bool
  deriving Fintype, DecidableEq

structure AuxiliaryCharge (d : ℕ) where
  base : Fin d
  probe : ℕ
  level : ℕ
  tag : AuxiliaryTag d
  deriving DecidableEq

/-- Data read at a helper's start. Occurrence identity and cyclic transmission
are supplied by S08/S19, not replaced by a statement of independence. -/
structure ChargePlacement where
  available : Bool
  pending : Bool
  cyclicOrderPreserved : Bool
  leftMargin : ℝ
  rightMargin : ℝ
  leftDepth : ℝ
  rightDepth : ℝ
  originOffset : ℝ

def LongPlacement (p : ChargePlacement) (clearance : ℝ) : Prop :=
  p.available = true ∧ p.pending = true ∧ p.cyclicOrderPreserved = true ∧
  clearance < p.leftMargin ∧ clearance < p.rightMargin ∧
  clearance < p.leftDepth ∧ clearance < p.rightDepth

/-- Charges are fixed before fresh interiors are integrated. Duplicate base
labels are allowed; the finite charge list keeps their provenance. -/
structure AuxiliarySpecification (d : ℕ) where
  charges : List (AuxiliaryCharge d)
  entries : ℕ

def AuxiliarySpecification.K {d : ℕ} (c : AuxiliarySpecification d) : ℕ :=
  c.charges.length
def auxiliaryBound (lambda g Cpath Cshell : ℝ) (n K : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (Cpath * n - (lambda * g / 2 - Cshell) * K))

/-- Type and finite side choices only. Near-link times belong to the address
code and are not hidden inside residual tags. -/
inductive WitnessTag (d : ℕ)
  | singular
  | twoBits (first second : Bit)
  | nearLink (source target : Fin 2)
  | auxiliary (main : Bit) (helper : AuxiliaryTag d)
  | failed
  deriving Fintype, DecidableEq

def emptyAuxiliary (d : ℕ) : AuxiliarySpecification d := ⟨[], 0⟩
@[simp] theorem empty_auxiliary_count (d : ℕ) : (emptyAuxiliary d).K = 0 := rfl
@[simp] theorem representative_at_start (X : ℤ → Fin 2 → ℤ) (a : ℤ) (P : ℝ) :
    representative X a a P = a := by simp [representative]
@[simp] theorem zero_erased_range (a b : ℤ) (P : ℝ) :
    erasedRange (fun _ _ => 0) a b P = 0 := by
  simp [erasedRange, erasedPosition]
@[simp] theorem empty_auxiliary_bound (lambda g Cpath Cshell : ℝ) :
    auxiliaryBound lambda g Cpath Cshell 0 0 = 1 := by simp [auxiliaryBound]

end CriticalFK.S21

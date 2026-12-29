import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Address data of §§11.1–11.2 (pp.197–200). All constructions are total;
positivity, nesting, counting and measurability are separate assertions. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace CriticalFK.S21

/-- The normalization in (11.1) is `2 / π²`, not `2 / π`. -/
structure Scales where
  T : ℝ
  R : ℕ
  N : ℝ
  b : ℝ
  deriving Inhabited

def Scales.g (s : Scales) : ℝ := Real.log s.R
def Scales.r (s : Scales) (j : ℕ) : ℝ := s.T / (s.R : ℝ) ^ j
def Scales.P (s : Scales) (j : ℕ) : ℝ :=
  (2 / Real.pi ^ 2) * s.r j * Real.log (s.r j)
def Scales.J (s : Scales) : ℕ := ⌊s.b * s.N / s.g⌋₊

/-- Half-open grid: the integer index of `[U+kr,U+(k+1)r)`. -/
def gridBox (r U t : ℝ) : ℤ := ⌊(t - U) / r⌋
def gridCell (r U : ℝ) (k : ℤ) : Set ℝ :=
  Set.Ico (U + k * r) (U + (k + 1) * r)

/-- The law is a measure even for invalid `T`; its mass is a separate fact. -/
def gridTranslation (T : ℝ) : Measure ℝ :=
  (ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ico 0 T)

/-- A probe and its assignment keep integer endpoints; small strides can give
empty assignments. `h` is the fixed additional buffer omission. -/
def IsProbe (K φ : ℕ) (lo hi i : ℤ) : Prop :=
  lo ≤ i ∧ i ≤ hi ∧ i % (K : ℤ) = φ
def assignedLevels (K h : ℕ) (i : ℤ) : Finset ℤ :=
  Finset.Ioc (i - K) (i - 3 - h)

/-- Full labeled leaves include inactive representatives and coincident times. -/
structure Leaves (n : ℕ) where
  time : Fin n → ℤ
  depth : Fin n → ℕ

def Leaves.active {n : ℕ} (F : Leaves n) (j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun e => j ≤ F.depth e
def Leaves.boxes {n : ℕ} (F : Leaves n) (s : Scales) (U : ℝ) (j : ℕ) : Finset ℤ :=
  (F.active j).image fun e => gridBox (s.r j) U (F.time e)
def Leaves.m {n : ℕ} (F : Leaves n) (s : Scales) (U : ℝ) (j : ℕ) : ℕ :=
  (F.boxes s U j).card
def Leaves.total {n : ℕ} (F : Leaves n) (s : Scales) (U : ℝ) : ℕ :=
  ∑ j ∈ Finset.range (s.J + 1), F.m s U j
def Leaves.V {n : ℕ} (F : Leaves n) (s : Scales) (U : ℝ) : ℝ :=
  s.g * F.total s U

/-- Finite address syntax. Terminal boxes are numbered relative to the first
root; there are two roots. Depths and label roles are supplied externally.
`tag` is a residual finite witness tag; `offset` is the finest base-grid choice.
No real times are enumerated by this code. -/
structure AddressCode (R J n A B : ℕ) where
  terminal : Fin n → Fin (2 * R ^ J)
  tag : Fin n → Fin A
  offset : Fin n → Fin B
  deriving Fintype, DecidableEq

def AddressCode.Valid {R J n A B : ℕ} (c : AddressCode R J n A B)
    (depth : Fin n → ℕ) : Prop :=
  ∀ e, depth e ≤ J ∧ (c.terminal e).val < 2 * R ^ depth e
def AddressCode.box {R J n A B : ℕ} (c : AddressCode R J n A B)
    (depth : Fin n → ℕ) (e : Fin n) (j : ℕ) : ℕ :=
  (c.terminal e).val / R ^ (depth e - j)
def AddressCode.boxes {R J n A B : ℕ} (c : AddressCode R J n A B)
    (depth : Fin n → ℕ) (j : ℕ) : Finset ℕ :=
  (Finset.univ.filter fun e => j ≤ depth e).image fun e => c.box depth e j
def AddressCode.total {R J n A B : ℕ} (c : AddressCode R J n A B)
    (depth : Fin n → ℕ) : ℕ :=
  ∑ j ∈ Finset.range (J + 1), (c.boxes depth j).card
def codeCount (R J n A B : ℕ) (depth : Fin n → ℕ) (S : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : AddressCode R J n A B =>
    c.Valid depth ∧ c.total depth = S).card

/-- Exact geometric encoding; the first root is `floor(-U/T)`. -/
def Encodes {R J n A B : ℕ} (c : AddressCode R J n A B)
    (F : Leaves n) (s : Scales) (U : ℝ) : Prop :=
  R = s.R ∧ J = s.J ∧ c.Valid F.depth ∧
  ∀ e, (c.terminal e).val =
    gridBox (s.r (F.depth e)) U (F.time e) -
      gridBox s.T U 0 * (R : ℤ) ^ F.depth e

/-- Empty leaves and empty codes are genuine objects, not an existence axiom. -/
def emptyLeaves : Leaves 0 := ⟨Fin.elim0, Fin.elim0⟩
def emptyCode (R J A B : ℕ) : AddressCode R J 0 A B :=
  ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩

@[simp] theorem r_zero (s : Scales) : s.r 0 = s.T := by simp [Scales.r]
@[simp] theorem empty_volume (s : Scales) (U : ℝ) : emptyLeaves.V s U = 0 := by
  simp [Leaves.V, Leaves.total, Leaves.m, Leaves.boxes, Leaves.active]
@[simp] theorem empty_code_total (R J A B : ℕ) :
    (emptyCode R J A B).total Fin.elim0 = 0 := by
  simp [AddressCode.total, AddressCode.boxes]

end CriticalFK.S21

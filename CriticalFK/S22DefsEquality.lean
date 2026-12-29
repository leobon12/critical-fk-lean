import CriticalFK.F09Definitions
import CriticalFK.F10Definitions
import Mathlib.MeasureTheory.Constructions.Pi

/-! S22, pp. 204–206. Equality smoothing. The matrix/minor, raw signed law,
range bins and chunk scales have existing definitions in F09/F10 and are reused.
All intervals index moves: state t is immediately before move t. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace CriticalFK.S22

/-- Central fourth, rounded inward. Empty for reversed or very short gaps. -/
def middleChunk (l r : ℤ) : Finset ℤ :=
  Finset.Ico (l + (3 * (r - l) + 7) / 8) (l + 5 * (r - l) / 8)

/-- Displacement of one coordinate over a finite set of moves. -/
def chunkDisplacement (C : Finset ℤ) (x : ℤ → Fin 2 → ℤ) (a : Fin 2) : ℤ :=
  ∑ t ∈ C, x t a

/-- Height using only the specified finite horizon; negative states are allowed. -/
def horizonHeight (H : Finset ℤ) (x : ℤ → Fin 2 → ℤ) (t : ℤ) (a : Fin 2) : ℤ :=
  ∑ q ∈ H, if q < t then x q a else 0

/-- Coefficient of a whole chunk in a coordinate-labelled row. -/
def equalityCoefficient (l r u v : ℤ) (a b c : Fin 2) : ℤ :=
  (if r ≤ u ∧ c = a then 1 else 0) - (if r ≤ v ∧ c = b then 1 else 0)

/-- All chunks are entirely before or after each tested state. -/
def NoSplit (C : Finset ℤ) (t : ℤ) : Prop :=
  (∀ q ∈ C, q < t) ∨ (∀ q ∈ C, t ≤ q)

/-- Coefficient without reference to an interval representation; empty chunks
have coefficient zero. Cross-coordinate rows retain both coordinate columns. -/
def setCoefficient (C : Finset ℤ) (u v : ℤ) (a b c : Fin 2) : ℤ :=
  (if C.Nonempty ∧ (∀ q ∈ C, q < u) ∧ c = a then 1 else 0) -
  (if C.Nonempty ∧ (∀ q ∈ C, q < v) ∧ c = b then 1 else 0)

/-- Canonical row matrix once endpoints, coordinates and chunks are fixed. -/
def equalityMatrix {e k : ℕ} (C : Fin k → Finset ℤ)
    (u v : Fin e → ℤ) (a b : Fin e → Fin 2) :
    Matrix (Fin e) (Fin k × Fin 2) ℤ :=
  fun i j => setCoefficient (C j.1) (u i) (v i) (a i) (b i) j.2

example : middleChunk 0 16 = Finset.Ico 6 10 := by decide
example (x : ℤ → Fin 2 → ℤ) (a : Fin 2) : chunkDisplacement ∅ x a = 0 := by
  simp [chunkDisplacement]
example (x : ℤ → Fin 2 → ℤ) (a : Fin 2) : horizonHeight ∅ x 7 a = 0 := by
  simp [horizonHeight]
example (u v : ℤ) (a b c : Fin 2) : setCoefficient ∅ u v a b c = 0 := by
  simp [setCoefficient]
example (u v : ℤ) (a b : Fin 2) : NoSplit ∅ u := by simp [NoSplit]
example : equalityCoefficient 0 4 4 0 0 0 0 = 1 := by decide
example : equalityMatrix (k := 0) (e := 0) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) =
    (fun i _ => Fin.elim0 i) := by
  funext i
  exact Fin.elim0 i

end CriticalFK.S22

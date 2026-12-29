import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Finite, quantitative data for Lemma 11.9 and Proposition 11.10 (pp. 205–206).
The probability weights below are joint point masses in fixed range bins, as in (11.12).
The shifts include all the increments on which the paper has already conditioned. -/

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace CriticalFK.F09

variable {E L : Type*} [Fintype E] [Fintype L]

/-- A genuine nonzero minor of the original integer matrix, including the empty minor. -/
structure Minor (M : Matrix E L ℤ) where
  size : ℕ
  row : Fin size ↪ E
  col : Fin size ↪ L
  det_ne_zero : (M.submatrix row col).det ≠ 0

/-- Logarithmic profit of the selected original rows and columns. -/
def Minor.profit {M : Matrix E L ℤ} (D : Minor M) (w : E → ℝ) (a : L → ℝ) : ℝ :=
  (∑ j, Real.log (a (D.col j))) - ∑ i, Real.log (w (D.row i))

/-- Rank over the rationals of the indicated rectangular threshold submatrix. -/
def thresholdRank (M : Matrix E L ℤ) (w : E → ℝ) (a : L → ℝ) (t : ℝ) : ℕ := by
  classical
  exact Matrix.rank (fun (i : {e // Real.log (w e) ≤ t})
    (j : {l // t ≤ Real.log (a l)}) => (M i.val j.val : ℚ))

/-- The integral (11.13), with Lebesgue measure on the real line. -/
def rankIntegral (M : Matrix E L ℤ) (w : E → ℝ) (a : L → ℝ) : ℝ :=
  ∫ t : ℝ, (thresholdRank M w a t : ℝ)

/-- A finite set of displacement values in the specified bins and equality slabs. -/
def InSlabs (M : Matrix E L ℤ) (w : E → ℝ) (a B : L → ℝ)
    (shift : E → ℝ) (x : L → ℤ) : Prop :=
  (∀ l, |(x l : ℝ)| ≤ a l * B l) ∧
  ∀ e, |((M.mulVec x) e : ℝ) - shift e| ≤ w e

/-- A rooted forest after deleting its root columns. Each vertex labels its
unique edge toward its parent. Roots themselves have no column. This is the
forest used on p. 206; `size` is its number of vertices minus components. -/
structure Forest where
  size : ℕ
  parent : Fin size → Option (Fin size)
  parent_lt : ∀ i j, parent i = some j → j < i
  /-- Coordinate used at the child endpoint of this edge. -/
  color : Fin size → Fin 2
  /-- Coordinate used at the parent endpoint; it may differ from the child's. -/
  parentColor : Fin size → Fin 2
  /-- Allows either orientation of the original row and chosen block shifts.
  In the application it is a sign; the rank assertion allows any rational value. -/
  parentCoefficient : Fin size → ℚ

/-- Different coordinate types are retained, as required in the paper. -/
def Forest.matrix (F : Forest) : Matrix (Fin F.size) (Fin F.size) ℚ :=
  fun i j => (if i = j then 1 else 0) -
    (if F.parent i = some j ∧ F.parentColor i = F.color j
      then F.parentCoefficient i else 0)

/-- Explicit independent block shifts in one scale band. These are linear maps
from shifts of the time blocks to displacements of the available gap chunks.
The displayed identity says that the equality rows act as colored forest edges.
It is required only for precise rows. -/
structure ForestBand (M : Matrix E L ℤ) (w : E → ℝ) (a : L → ℝ) where
  lower : ℝ
  upper : ℝ
  forest : Forest
  row : Fin forest.size ↪ E
  precise : Finset (Fin forest.size)
  width_le : ∀ i ∈ precise, Real.log (w (row i)) ≤ lower
  shifts : Matrix L (Fin forest.size) ℚ
  available : ∀ l i, shifts l i ≠ 0 → upper ≤ Real.log (a l)
  acts : ∀ i ∈ precise, ∀ j,
    ∑ l, (M (row i) l : ℚ) * shifts l j = forest.matrix i j

end CriticalFK.F09

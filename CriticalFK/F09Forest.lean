import CriticalFK.F09Definitions
import Mathlib.LinearAlgebra.Matrix.Block

noncomputable section
open scoped BigOperators
namespace CriticalFK.F09

theorem Forest.diag_eq_one (F : Forest) (i : Fin F.size) : F.matrix i i = 1 := by
  have h : F.parent i ≠ some i := fun h => (lt_irrefl i) (F.parent_lt i i h)
  simp [Forest.matrix, h]

theorem Forest.above_diagonal (F : Forest) {i j : Fin F.size} (h : i < j) :
    F.matrix i j = 0 := by
  have hp : F.parent i ≠ some j := fun hp => (lt_asymm h) (F.parent_lt i j hp)
  simp [Forest.matrix, ne_of_lt h, hp]

/-- Deleting matching rows and columns from the colored forest leaves a
triangular matrix with diagonal one. Color changes do not affect its rank. -/
theorem Forest.det_restrict (F : Forest) (s : Finset (Fin F.size)) :
    (F.matrix.submatrix (fun i : s => i.val) (fun j : s => j.val)).det = 1 := by
  classical
  rw [Matrix.det_of_isLowerTriangular]
  · simp [F.diag_eq_one]
  · intro i j h
    exact F.above_diagonal h

theorem forest_threshold_rank {E L : Type*} [Fintype E] [Fintype L]
    (M : Matrix E L ℤ) (w : E → ℝ) (a : L → ℝ)
    (F : ForestBand M w a) (t : ℝ) (ht : t ∈ Set.Icc F.lower F.upper) :
    F.precise.card ≤ thresholdRank M w a t := by
  classical
  let R := {e // Real.log (w e) ≤ t}
  let C := {l // t ≤ Real.log (a l)}
  let Q : Matrix R C ℚ := fun i j => (M i.val j.val : ℚ)
  let r : F.precise → R := fun i => ⟨F.row i.val, (F.width_le _ i.property).trans ht.1⟩
  let A : Matrix F.precise C ℚ := Q.submatrix r id
  let B : Matrix C F.precise ℚ := fun l j => F.shifts l.val j.val
  have hab : A * B = F.forest.matrix.submatrix
      (fun i : F.precise => i.val) (fun j : F.precise => j.val) := by
    ext i j
    change (∑ l : C, (M (F.row i.val) l.val : ℚ) * F.shifts l.val j.val) =
      F.forest.matrix i.val j.val
    rw [← F.acts _ i.property j.val]
    apply Fintype.sum_of_injective (fun l : C => l.val) Subtype.val_injective
    · intro l hl
      have hl' : ¬ t ≤ Real.log (a l) := by
        intro h
        exact hl ⟨⟨l, h⟩, rfl⟩
      have hz : F.shifts l j.val = 0 := by
        by_contra hn
        exact hl' (ht.2.trans (F.available l j.val hn))
      simp [hz]
    · intro l
      rfl
  have hdet : (A * B).det ≠ 0 := by rw [hab, F.forest.det_restrict]; norm_num
  calc F.precise.card = (A * B).rank := by
        rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_coe]
    _ ≤ A.rank := Matrix.rank_mul_le_left A B
    _ ≤ Q.rank := Matrix.rank_submatrix_le Q r id
    _ = thresholdRank M w a t := rfl

/-- A compiled witness for the forest data, including the empty edge set. -/
def emptyForest : Forest where
  size := 0
  parent := Fin.elim0
  parent_lt := fun i => Fin.elim0 i
  color := Fin.elim0
  parentColor := Fin.elim0
  parentCoefficient := Fin.elim0

def emptyForestBand {E L : Type*} [Fintype E] [Fintype L]
    (M : Matrix E L ℤ) (w : E → ℝ) (a : L → ℝ) (lo hi : ℝ) : ForestBand M w a where
  lower := lo
  upper := hi
  forest := emptyForest
  row := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  precise := ∅
  width_le := by simp
  shifts := fun _ i => Fin.elim0 i
  available := fun _ i => Fin.elim0 i
  acts := by simp

#print axioms forest_threshold_rank
end CriticalFK.F09

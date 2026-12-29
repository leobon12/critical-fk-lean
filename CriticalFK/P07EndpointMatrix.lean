import CriticalFK.P07GeometricRows

noncomputable section
open scoped BigOperators

namespace CriticalFK.P07.OU

theorem endpointCov_symm {κ w a b : ℝ} (i j : Bool) :
    endpointCov κ w a b i j = endpointCov κ w b a j i := by
  cases i <;> cases j <;> simp only [endpointCov]
  · exact covariance_symm _ _ _
  · rw [covariance_symm κ a (b + w), covariance_symm κ a b]
  · rw [covariance_symm κ (a + w) b, covariance_symm κ a b]
  · rw [covariance_symm κ (a + w) (b + w), covariance_symm κ a (b + w),
      covariance_symm κ (a + w) b, covariance_symm κ a b]
    ring

/-- The relative covariance error of all the normalized endpoint pairs. -/
def endpointError {m : ℕ} (κ w : ℝ) (a : Fin m → ℝ) :
    Matrix (Fin m × Bool) (Fin m × Bool) ℝ :=
  fun p q => endpointCov κ w (a p.1) (a q.1) p.2 q.2 - (1 : Matrix _ _ ℝ) p q

theorem endpointError_symm {m : ℕ} (κ w : ℝ) (a : Fin m → ℝ) (p q : Fin m × Bool) :
    endpointError κ w a p q = endpointError κ w a q p := by
  simp only [endpointError, endpointCov_symm p.2 q.2, Matrix.one_apply, eq_comm]

theorem endpointError_same {m : ℕ} {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w)
    (a : Fin m → ℝ) (i : Fin m) (u v : Bool) :
    endpointError κ w a (i, u) (i, v) = 0 := by
  simp only [endpointError, endpointCov_self hκ hw]
  simp only [Matrix.one_apply, Prod.mk.injEq, true_and, sub_self]

theorem abs_endpointError_le {m : ℕ} {κ w L : ℝ} (hκ : 0 < κ) (hw : 0 < w)
    (hL : 0 ≤ L) {a : Fin m → ℝ} (ha : SeparatedBands w L a) (p q : Fin m × Bool) :
    |endpointError κ w a p q| ≤
      if p.1 = q.1 then 0 else
        Real.exp (-κ * L) ^ (p.1.val - q.1.val + (q.1.val - p.1.val)) := by
  rcases p with ⟨i,u⟩
  rcases q with ⟨j,v⟩
  simp only
  have ordered (i j : Fin m) (u v : Bool) (hij : i < j) :
      |endpointError κ w a (i,u) (j,v)| ≤
        Real.exp (-κ * L) ^ (j.val - i.val) := by
    have hab : a i + w ≤ a j := by linarith [ha i j hij]
    have hh := abs_endpointCov_ordered_le hκ hw hab u v
    have hd := band_distance hw.le ha hij
    have he : endpointError κ w a (i,u) (j,v) = endpointCov κ w (a i) (a j) u v := by
      simp [endpointError, Matrix.one_apply, hij.ne]
    rw [he]
    apply hh.trans
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    nlinarith
  rcases lt_trichotomy i j with hij | rfl | hji
  · simpa [hij.ne, Nat.sub_eq_zero_of_le hij.le] using ordered i j u v hij
  · simp [endpointError_same hκ hw]
  · rw [endpointError_symm]
    simpa [hji.ne', Nat.sub_eq_zero_of_le hji.le] using ordered j i v u hji

theorem endpointError_row {m : ℕ} {κ w L : ℝ} (hκ : 0 < κ) (hw : 0 < w)
    (hL : 0 < L) {a : Fin m → ℝ} (ha : SeparatedBands w L a) (p : Fin m × Bool) :
    (∑ q : Fin m × Bool, |endpointError κ w a p q|) ≤
      4 * (Real.exp (-κ * L) / (1 - Real.exp (-κ * L))) := by
  have hρ : Real.exp (-κ * L) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  calc
    _ ≤ ∑ q : Fin m × Bool, if p.1 = q.1 then 0 else
        Real.exp (-κ * L) ^ (p.1.val - q.1.val + (q.1.val - p.1.val)) :=
      Finset.sum_le_sum fun q _ => abs_endpointError_le hκ hw hL.le ha p q
    _ = 2 * ∑ j : Fin m, if p.1 = j then 0 else
        Real.exp (-κ * L) ^ (p.1.val - j.val + (j.val - p.1.val)) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ← two_mul, Finset.mul_sum]
    _ ≤ _ := by
      have hh := off_diagonal_geometric_row p.1 (Real.exp_pos (-κ * L)).le hρ
      linarith

theorem endpointError_square_row {m : ℕ} {κ w L : ℝ} (hκ : 0 < κ) (hw : 0 < w)
    (hL : 0 < L) {a : Fin m → ℝ} (ha : SeparatedBands w L a) (p : Fin m × Bool) :
    (∑ q : Fin m × Bool, endpointError κ w a p q ^ 2) ≤
      4 * (Real.exp (-2 * κ * L) / (1 - Real.exp (-2 * κ * L))) := by
  have hρ : Real.exp (-2 * κ * L) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  have hp : Real.exp (-κ * L) ^ 2 = Real.exp (-2 * κ * L) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc
    _ ≤ ∑ q : Fin m × Bool, if p.1 = q.1 then 0 else
        Real.exp (-2 * κ * L) ^ (p.1.val - q.1.val + (q.1.val - p.1.val)) := by
      apply Finset.sum_le_sum
      intro q _
      have hh := abs_endpointError_le hκ hw hL.le ha p q
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rw [sq_abs] at hsq
      split_ifs at hh hsq ⊢ with he
      · simpa using hsq
      · rw [← pow_mul, Nat.mul_comm _ 2, pow_mul, hp] at hsq
        exact hsq
    _ = 2 * ∑ j : Fin m, if p.1 = j then 0 else
        Real.exp (-2 * κ * L) ^ (p.1.val - j.val + (j.val - p.1.val)) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ← two_mul, Finset.mul_sum]
    _ ≤ _ := by
      have hh := off_diagonal_geometric_row p.1 (Real.exp_pos (-2 * κ * L)).le hρ
      linarith

end CriticalFK.P07.OU

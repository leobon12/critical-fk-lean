import CriticalFK.P07EndpointMatrix
import CriticalFK.P07MatrixSpectrum

noncomputable section
open scoped BigOperators

namespace CriticalFK.P07.OU

theorem exp_rate_gap_le {κ L : ℝ} (hκ : 1 ≤ κ) (hL : 16 ≤ L) :
    Real.exp (-κ * L) ≤ 1 / 17 := by
  have hkl : 16 ≤ κ * L := by nlinarith
  have he : 17 ≤ Real.exp (κ * L) := by linarith [Real.add_one_le_exp (κ * L)]
  rw [neg_mul, Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) he

theorem endpointError_hermitian {m : ℕ} (κ w : ℝ) (a : Fin m → ℝ) :
    (endpointError κ w a).IsHermitian := by
  ext p q
  simpa only [Matrix.conjTranspose_apply, starRingEnd_apply, star_trivial] using
    endpointError_symm κ w a q p

theorem endpointError_row_small {m : ℕ} {κ w L : ℝ} (hκ : 1 ≤ κ) (hw : 0 < w)
    (hL : 16 ≤ L) {a : Fin m → ℝ} (ha : SeparatedBands w L a) (p : Fin m × Bool) :
    (∑ q, |endpointError κ w a p q|) ≤ 1 / 4 := by
  have hr := exp_rate_gap_le hκ hL
  have hd : 0 < 1 - Real.exp (-κ * L) := by linarith
  have hh := endpointError_row (by linarith : 0 < κ) hw (by linarith : 0 < L) ha p
  apply hh.trans
  rw [← mul_div_assoc, div_le_iff₀ hd]
  linarith

theorem endpointError_row_decay {m : ℕ} {κ w L : ℝ} (hκ : 1 ≤ κ) (hw : 0 < w)
    (hL : 16 ≤ L) {a : Fin m → ℝ} (ha : SeparatedBands w L a) (p : Fin m × Bool) :
    (∑ q, |endpointError κ w a p q|) ≤ 8 * Real.exp (-κ * L) := by
  have hr := exp_rate_gap_le hκ hL
  have hp := Real.exp_pos (-κ * L)
  have hd : 0 < 1 - Real.exp (-κ * L) := by linarith
  have hh := endpointError_row (by linarith : 0 < κ) hw (by linarith : 0 < L) ha p
  apply hh.trans
  rw [← mul_div_assoc, div_le_iff₀ hd]
  nlinarith

theorem endpointError_square_sum {m : ℕ} {κ w L : ℝ} (hκ : 1 ≤ κ) (hw : 0 < w)
    (hL : 16 ≤ L) {a : Fin m → ℝ} (ha : SeparatedBands w L a) :
    (∑ p, ∑ q, endpointError κ w a p q ^ 2) ≤
      16 * (m : ℝ) * Real.exp (-2 * κ * L) := by
  have hr : Real.exp (-2 * κ * L) ≤ 1 / 17 := by
    convert exp_rate_gap_le (κ := 2 * κ) (by linarith) hL using 1 <;> congr 1 <;> ring
  have hp := Real.exp_pos (-2 * κ * L)
  have hd : 0 < 1 - Real.exp (-2 * κ * L) := by linarith
  have hb (p : Fin m × Bool) : (∑ q, endpointError κ w a p q ^ 2) ≤
      8 * Real.exp (-2 * κ * L) := by
    have hh := endpointError_square_row (by linarith : 0 < κ) hw
      (by linarith : 0 < L) ha p
    apply hh.trans
    rw [← mul_div_assoc, div_le_iff₀ hd]
    nlinarith
  calc
    _ ≤ ∑ _p : Fin m × Bool, 8 * Real.exp (-2 * κ * L) :=
      Finset.sum_le_sum fun p _ => hb p
    _ = _ := by simp; ring

/-- The modewise eigenvalue and squared-trace estimates. -/
theorem endpoint_spectral_bounds {m : ℕ} {κ w L : ℝ} (hκ : 1 ≤ κ) (hw : 0 < w)
    (hL : 16 ≤ L) {a : Fin m → ℝ} (ha : SeparatedBands w L a) :
    let hA := endpointError_hermitian κ w a
    (∀ i, |hA.eigenvalues i| ≤ 1 / 4) ∧
    (∀ i, |hA.eigenvalues i| ≤ 8 * Real.exp (-κ * L)) ∧
    (∑ i, hA.eigenvalues i ^ 2) ≤ 16 * (m : ℝ) * Real.exp (-2 * κ * L) := by
  dsimp only
  refine ⟨Gaussian.matrix_eigenvalue_le_row _ (endpointError_row_small hκ hw hL ha),
    Gaussian.matrix_eigenvalue_le_row _ (endpointError_row_decay hκ hw hL ha), ?_⟩
  rw [Gaussian.matrix_sum_eigenvalue_sq]
  exact endpointError_square_sum hκ hw hL ha

end CriticalFK.P07.OU

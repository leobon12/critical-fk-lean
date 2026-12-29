import CriticalFK.P07DiagonalGaussian

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace CriticalFK.P07.Gaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_covariance_spectral {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x y : EuclideanSpace ℝ ι) :
    inner ℝ x (y + A.toEuclideanLin y) =
      ∑ i, (1 + hA.eigenvalues i) * inner ℝ (hA.eigenvectorBasis i) x *
        inner ℝ (hA.eigenvectorBasis i) y := by
  rw [← hA.eigenvectorBasis.sum_inner_mul_inner x (y + A.toEuclideanLin y)]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_add_right,
    ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) (hA.eigenvectorBasis i) y,
    matrix_eigen_apply hA, real_inner_smul_left, real_inner_comm x]
  ring

/-- The finite-dimensional Gaussian density estimate for an actual law,
identified by its covariance rather than defined from spectral coordinates. -/
theorem centered_matrix_density (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (hr : ∀ i, ∑ j, |A i j| ≤ 1 / 2)
    (hmean : ∫ x, x ∂μ = 0)
    (hcov : ∀ x y, covarianceBilin μ x y = inner ℝ x (y + A.toEuclideanLin y)) :
    ∃ q : EuclideanSpace ℝ ι → ℝ≥0∞, Measurable q ∧
      μ = (stdGaussian (EuclideanSpace ℝ ι)).withDensity q ∧
      (∫⁻ x, q x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (Real.exp (∑ i, ∑ j, A i j ^ 2)) := by
  have hv (i) : 0 ≤ 1 + hA.eigenvalues i := by
    have hh := matrix_eigenvalue_le_row hA hr i
    linarith [neg_abs_le (hA.eigenvalues i)]
  have he := eq_diagonalLaw μ hA.eigenvectorBasis (fun i => 1 + hA.eigenvalues i)
    hv hmean (fun x y => (hcov x y).trans (matrix_covariance_spectral hA x y))
  rw [he]
  exact matrix_gaussian_density hA hr

end CriticalFK.P07.Gaussian

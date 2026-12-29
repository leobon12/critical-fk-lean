import CriticalFK.P07GaussianHilbert
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Gershgorin

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace CriticalFK.P07.Gaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_eigenvalue_le_row {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {r : ℝ} (hr : ∀ i, ∑ j, |A i j| ≤ r) (i : ι) : |hA.eigenvalues i| ≤ r := by
  have he : Module.End.HasEigenvalue (Matrix.toLin' A) (hA.eigenvalues i) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := (hA.eigenvectorBasis i).ofLp)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · exact hA.mulVec_eigenvectorBasis i
    · intro hz
      apply hA.eigenvectorBasis.toBasis.ne_zero i
      ext j
      exact congrFun hz j
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball he
  rw [Metric.mem_closedBall, Real.dist_eq] at hk
  have hdiag := abs_add_le (hA.eigenvalues i - A k k) (A k k)
  have hsum := Finset.sum_erase_add Finset.univ (fun j => |A k j|) (Finset.mem_univ k)
  simp only [Real.norm_eq_abs] at hk
  rw [sub_add_cancel] at hdiag
  linarith [hr k]

theorem matrix_eigen_apply {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    A.toEuclideanLin (hA.eigenvectorBasis i) =
      hA.eigenvalues i • hA.eigenvectorBasis i := by
  apply WithLp.ofLp_injective
  exact hA.mulVec_eigenvectorBasis i

/-- The Hilbert–Schmidt trace can be computed either from the eigenvalues
or from the actual matrix entries. -/
theorem matrix_sum_eigenvalue_sq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (∑ i, hA.eigenvalues i ^ 2) = ∑ i, ∑ j, A i j ^ 2 := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    A.toEuclideanLin.toContinuousLinearMap
  have h1 := LFPPAnalyticity.P02.trace_gram_eq_sum_norm_sq T hA.eigenvectorBasis
  have h2 := LFPPAnalyticity.P02.trace_gram_eq_sum_norm_sq T (EuclideanSpace.basisFun ι ℝ)
  have hnorm (i : ι) : ‖T (hA.eigenvectorBasis i)‖ ^ 2 = hA.eigenvalues i ^ 2 := by
    change ‖A.toEuclideanLin (hA.eigenvectorBasis i)‖ ^ 2 = _
    rw [matrix_eigen_apply hA, norm_smul, Real.norm_eq_abs,
      OrthonormalBasis.norm_eq_one, mul_one, sq_abs]
  have hcol (j : ι) : ‖T (EuclideanSpace.basisFun ι ℝ j)‖ ^ 2 = ∑ i, A i j ^ 2 := by
    change ‖A.toEuclideanLin (EuclideanSpace.basisFun ι ℝ j)‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.single, Matrix.mulVec_single_one,
      Real.norm_eq_abs, sq_abs, Matrix.col_apply]
  simp_rw [hnorm] at h1
  simp_rw [hcol] at h2
  rw [← h1, h2, Finset.sum_comm]

theorem matrix_gaussian_density {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hr : ∀ i, ∑ j, |A i j| ≤ 1 / 2) :
    ∃ q : EuclideanSpace ℝ ι → ℝ≥0∞, Measurable q ∧
      (Measure.pi (fun i => gaussianReal 0 (1 + hA.eigenvalues i).toNNReal)).map
        (fun x => ∑ i, x i • hA.eigenvectorBasis i) =
          (stdGaussian (EuclideanSpace ℝ ι)).withDensity q ∧
      (∫⁻ x, q x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (Real.exp (∑ i, ∑ j, A i j ^ 2)) := by
  have h := finite_observation_density hA.eigenvalues (matrix_eigenvalue_le_row hA hr)
    (fun x => ∑ i, x i • hA.eigenvectorBasis i) (by fun_prop)
  rw [← stdGaussian_eq_map_pi_orthonormalBasis hA.eigenvectorBasis,
    matrix_sum_eigenvalue_sq hA] at h
  exact h

end CriticalFK.P07.Gaussian

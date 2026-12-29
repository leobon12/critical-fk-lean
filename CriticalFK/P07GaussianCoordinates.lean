import CriticalFK.P07GaussianMatrixLaw
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace CriticalFK.P07.Gaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem gaussian_coordinate_memLp (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ]
    (i : ι) : MemLp (fun x : EuclideanSpace ℝ ι => x i) 2 μ := by
  exact ((IsGaussian.hasGaussianLaw_id (μ := μ)).map (EuclideanSpace.proj i)).memLp_two

theorem mean_eq_zero_of_coordinates (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ]
    (hmean : ∀ i, ∫ x : EuclideanSpace ℝ ι, x i ∂μ = 0) : ∫ x, x ∂μ = 0 := by
  ext i
  have he := (EuclideanSpace.proj i).integral_comp_comm (μ := μ) IsGaussian.integrable_id
  change (∫ x : EuclideanSpace ℝ ι, x i ∂μ) = (∫ x : EuclideanSpace ℝ ι, id x ∂μ) i at he
  change (∫ x : EuclideanSpace ℝ ι, x ∂μ) i = 0
  simpa only [id_eq, hmean] using he.symm

theorem covariance_eq_matrix_of_coordinates
    (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] (A : Matrix ι ι ℝ)
    (hcov : ∀ i j, cov[fun z : EuclideanSpace ℝ ι => z i,
      fun z => z j; μ] = (if i = j then 1 else 0) + A i j)
    (x y : EuclideanSpace ℝ ι) :
    covarianceBilin μ x y = inner ℝ x (y + A.toEuclideanLin y) := by
  rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
  have he (x z : EuclideanSpace ℝ ι) : inner ℝ x z = ∑ i, x i * z i := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
    congr 1
    ext i
    ring
  simp_rw [he]
  rw [covariance_fun_sum_fun_sum
    (fun i => (gaussian_coordinate_memLp μ i).const_mul (x i))
    (fun j => (gaussian_coordinate_memLp μ j).const_mul (y j))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov]
  apply Finset.sum_congr rfl
  intro i _
  simp only [PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_add]
  rw [Finset.sum_add_distrib]
  simp only [mul_ite, mul_one, mul_zero]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro j _
    ring

theorem centered_matrix_density_of_coordinates
    (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (hr : ∀ i, ∑ j, |A i j| ≤ 1 / 2)
    (hmean : ∀ i, ∫ x : EuclideanSpace ℝ ι, x i ∂μ = 0)
    (hcov : ∀ i j, cov[fun z : EuclideanSpace ℝ ι => z i,
      fun z => z j; μ] = (if i = j then 1 else 0) + A i j) :
    ∃ q : EuclideanSpace ℝ ι → ℝ≥0∞, Measurable q ∧
      μ = (stdGaussian (EuclideanSpace ℝ ι)).withDensity q ∧
      (∫⁻ x, q x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (Real.exp (∑ i, ∑ j, A i j ^ 2)) :=
  centered_matrix_density μ A hA hr (mean_eq_zero_of_coordinates μ hmean)
    (covariance_eq_matrix_of_coordinates μ A hcov)

end CriticalFK.P07.Gaussian

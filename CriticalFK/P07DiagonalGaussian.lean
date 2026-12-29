import CriticalFK.P07MatrixSpectrum

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace CriticalFK.P07.Gaussian

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def diagonalLaw (b : OrthonormalBasis ι ℝ E) (v : ι → ℝ) : Measure E :=
  (Measure.pi fun i => gaussianReal 0 (v i).toNNReal).map
    (fun x => ∑ i, x i • b i)

def diagonalFactor (b : OrthonormalBasis ι ℝ E) (v : ι → ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] E :=
  ∑ i, (EuclideanSpace.proj i).smulRight (Real.sqrt (v i) • b i)

theorem diagonalFactor_apply (b : OrthonormalBasis ι ℝ E) (v : ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    diagonalFactor b v x = ∑ i, (Real.sqrt (v i) * x i) • b i := by
  simp [diagonalFactor, smul_smul, mul_comm]

theorem diagonalLaw_eq_map (b : OrthonormalBasis ι ℝ E) (v : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) :
    diagonalLaw b v = (stdGaussian (EuclideanSpace ℝ ι)).map (diagonalFactor b v) := by
  have hscale (i : ι) : (gaussianReal 0 1).map (fun x => Real.sqrt (v i) * x) =
      gaussianReal 0 (v i).toNNReal := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.coe_injective
      simp [Real.sq_sqrt (hv i), Real.toNNReal_of_nonneg (hv i)]
  have hm : Measurable fun x : ι → ℝ => ∑ i, x i • b i := by fun_prop
  have hms : Measurable fun x : ι → ℝ => fun i => Real.sqrt (v i) * x i := by fun_prop
  unfold diagonalLaw
  simp_rw [← hscale]
  rw [← Measure.pi_map_pi (fun i => (by fun_prop : Measurable (fun x : ℝ =>
    Real.sqrt (v i) * x)).aemeasurable), Measure.map_map hm hms,
    stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun ι ℝ),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [Function.comp_def, diagonalFactor_apply, smul_smul, mul_comm]

theorem diagonalFactor_adjoint (b : OrthonormalBasis ι ℝ E) (v : ι → ℝ)
    (x : E) (i : ι) :
    (diagonalFactor b v).adjoint x i = Real.sqrt (v i) * inner ℝ (b i) x := by
  rw [← EuclideanSpace.basisFun_inner (ι := ι) (𝕜 := ℝ)
    (x := (diagonalFactor b v).adjoint x) (i := i),
    (diagonalFactor b v).adjoint_inner_right]
  simp [diagonalFactor_apply, real_inner_smul_left]

theorem diagonalLaw_isGaussian (b : OrthonormalBasis ι ℝ E) (v : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) : IsGaussian (diagonalLaw b v) := by
  rw [diagonalLaw_eq_map b v hv]
  infer_instance

theorem diagonalLaw_mean (b : OrthonormalBasis ι ℝ E) (v : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) : ∫ x, x ∂diagonalLaw b v = 0 := by
  rw [diagonalLaw_eq_map b v hv, integral_map (by fun_prop) (by fun_prop)]
  change (∫ x, (diagonalFactor b v) (id x) ∂stdGaussian (EuclideanSpace ℝ ι)) = _
  rw [(diagonalFactor b v).integral_comp_comm IsGaussian.integrable_id]
  simp [integral_id_stdGaussian]

theorem diagonalLaw_covariance (b : OrthonormalBasis ι ℝ E) (v : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) (x y : E) :
    covarianceBilin (diagonalLaw b v) x y =
      ∑ i, v i * inner ℝ (b i) x * inner ℝ (b i) y := by
  rw [diagonalLaw_eq_map b v hv,
    covarianceBilin_map IsGaussian.memLp_two_id (diagonalFactor b v),
    covarianceBilin_stdGaussian, innerSL_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, diagonalFactor_adjoint, star_trivial]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = Real.sqrt (v i) ^ 2 * inner ℝ (b i) x * inner ℝ (b i) y := by ring
    _ = _ := by rw [Real.sq_sqrt (hv i)]

/-- Identification of a centered Gaussian from its diagonal covariance. -/
theorem eq_diagonalLaw (μ : Measure E) [IsGaussian μ]
    (b : OrthonormalBasis ι ℝ E) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hmean : ∫ x, x ∂μ = 0)
    (hcov : ∀ x y, covarianceBilin μ x y =
      ∑ i, v i * inner ℝ (b i) x * inner ℝ (b i) y) :
    μ = diagonalLaw b v := by
  letI := diagonalLaw_isGaussian b v hv
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [hmean, diagonalLaw_mean b v hv]
  · ext x y
    rw [hcov, diagonalLaw_covariance b v hv]

end CriticalFK.P07.Gaussian

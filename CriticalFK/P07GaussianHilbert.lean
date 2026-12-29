import CriticalFK.P07GaussianFinite
import CriticalFK.P07DensityMap

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalFK.P07.Gaussian

/-- The finite eigenbasis density bound, after any measurable reconstruction. -/
theorem finite_observation_density
    {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (δ : ι → ℝ) (hb : ∀ i, |δ i| ≤ 1 / 2)
    (f : (ι → ℝ) → E) (hf : Measurable f) :
    ∃ q : E → ℝ≥0∞, Measurable q ∧
      (Measure.pi (fun i => gaussianReal 0 (1 + δ i).toNNReal)).map f =
        ((Measure.pi (fun _ : ι => gaussianReal 0 1)).map f).withDensity q ∧
      (∫⁻ x, q x ^ 2 ∂(Measure.pi (fun _ : ι => gaussianReal 0 1)).map f) ≤
        ENNReal.ofReal (Real.exp (∑ i, δ i ^ 2)) := by
  have hlo (i) : -1 < δ i := by linarith [neg_abs_le (δ i), hb i]
  have hhi (i) : δ i < 1 := by linarith [le_abs_self (δ i), hb i]
  have hv (i) : (1 + δ i).toNNReal = ⟨1 + δ i, by linarith [hlo i]⟩ :=
    Real.toNNReal_of_nonneg (by linarith [hlo i])
  apply map_density_secondMoment
    (Measure.pi fun _ : ι => gaussianReal 0 1)
    (Measure.pi fun i => gaussianReal 0 (1 + δ i).toNNReal)
    (fun x => ENNReal.ofReal (finiteDensity δ x))
    (measurable_finiteDensity δ).ennreal_ofReal
    (by simpa only [hv] using finite_gaussian_withDensity δ hlo)
    _ _ f hf
  simp_rw [← ENNReal.ofReal_pow (finiteDensity_nonneg δ _) 2]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finiteDensity_sq δ hlo hhi)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (integral_finiteDensity_sq_le δ hb)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem abs_eigenvalue_le_norm (S : E →L[ℝ] E) (hS : S.toLinearMap.IsSymmetric)
    (i : Fin (Module.finrank ℝ E)) : |hS.eigenvalues rfl i| ≤ ‖S‖ := by
  have h := S.le_opNorm (hS.eigenvectorBasis rfl i)
  change ‖S.toLinearMap _‖ ≤ _ at h
  rw [hS.apply_eigenvectorBasis rfl, norm_smul, RCLike.norm_ofReal,
    OrthonormalBasis.norm_eq_one, mul_one, mul_one] at h
  exact h

/-- The square trace is the sum of squared relative-covariance eigenvalues. -/
theorem trace_gram_eq_sum_eigenvalue_sq (S : E →L[ℝ] E)
    (hS : S.toLinearMap.IsSymmetric) :
    LinearMap.trace ℝ E (S.adjoint.comp S).toLinearMap =
      ∑ i, hS.eigenvalues rfl i ^ 2 := by
  rw [LFPPAnalyticity.P02.trace_gram_eq_sum_norm_sq S (hS.eigenvectorBasis rfl)]
  apply Finset.sum_congr rfl
  intro i _
  change ‖S.toLinearMap _‖ ^ 2 = _
  rw [hS.apply_eigenvectorBasis rfl, norm_smul, RCLike.norm_ofReal,
    OrthonormalBasis.norm_eq_one, mul_one, sq_abs]

variable [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian law with relative variances `1 + eigenvalue(S)` in the
orthonormal eigenbasis of `S`. -/
def eigenGaussian (S : E →L[ℝ] E) (hS : S.toLinearMap.IsSymmetric) : Measure E :=
  (Measure.pi fun i : Fin (Module.finrank ℝ E) =>
    gaussianReal 0 (1 + hS.eigenvalues rfl i).toNNReal).map
      (fun x => ∑ i, x i • hS.eigenvectorBasis rfl i)

/-- Small perturbation of the identity: the determinant estimate in Gaussian
Hilbert-space coordinates, with the squared Hilbert–Schmidt trace. -/
theorem small_covariance_density (S : E →L[ℝ] E) (hS : S.toLinearMap.IsSymmetric)
    (hsmall : ‖S‖ ≤ 1 / 2) :
    ∃ q : E → ℝ≥0∞, Measurable q ∧
      eigenGaussian S hS = (stdGaussian E).withDensity q ∧
      (∫⁻ x, q x ^ 2 ∂stdGaussian E) ≤
        ENNReal.ofReal (Real.exp (LinearMap.trace ℝ E (S.adjoint.comp S).toLinearMap)) := by
  have h := finite_observation_density (hS.eigenvalues rfl)
    (fun i => (abs_eigenvalue_le_norm S hS i).trans hsmall)
    (fun x => ∑ i, x i • hS.eigenvectorBasis rfl i) (by fun_prop)
  rw [stdGaussian_eq_map_pi_orthonormalBasis (hS.eigenvectorBasis rfl),
    trace_gram_eq_sum_eigenvalue_sq S hS]
  exact h

end CriticalFK.P07.Gaussian

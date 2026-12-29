import CriticalFK.P07GaussianScalar

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalFK.P07.Gaussian

open LFPPAnalyticity.GaussianLikelihood

theorem density_eq_likelihood {δ : ℝ} (hδ : -1 < δ) (x : ℝ) :
    (density δ x : ℂ) = likelihood (δ : ℂ) x := by
  rw [likelihood_ofReal δ (by linarith)]
  congr 1
  unfold density
  congr 2
  ring

variable {ι : Type*} [Fintype ι]

/-- Density in an orthonormal eigenbasis of the relative covariance. -/
def finiteDensity (δ : ι → ℝ) (x : ι → ℝ) : ℝ := ∏ i, density (δ i) (x i)

theorem finiteDensity_nonneg (δ : ι → ℝ) (x : ι → ℝ) :
    0 ≤ finiteDensity δ x := Finset.prod_nonneg fun _ _ => density_nonneg _ _

theorem measurable_finiteDensity (δ : ι → ℝ) : Measurable (finiteDensity δ) := by
  unfold finiteDensity
  exact Finset.measurable_prod _ fun i _ => (measurable_density _).comp (measurable_pi_apply i)

theorem finiteDensity_sq (δ : ι → ℝ) (x : ι → ℝ) :
    finiteDensity δ x ^ 2 = ∏ i, density (δ i) (x i) ^ 2 := by
  simp [finiteDensity, Finset.prod_pow]

theorem finiteDensity_eq_spectralLikelihood (δ : ι → ℝ)
    (hδ : ∀ i, -1 < δ i) (x : ι → ℝ) :
    (finiteDensity δ x : ℂ) = spectralLikelihood δ 1 x := by
  simp only [finiteDensity, Complex.ofReal_prod, spectralLikelihood_eq_prod, one_mul]
  exact Finset.prod_congr rfl fun i _ => density_eq_likelihood (hδ i) _

theorem integrable_finiteDensity_sq (δ : ι → ℝ)
    (hlo : ∀ i, -1 < δ i) (hhi : ∀ i, δ i < 1) :
    Integrable (fun x => finiteDensity δ x ^ 2)
      (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
  simp_rw [finiteDensity_sq]
  exact Integrable.fintype_prod fun i => integrable_density_sq (hlo i) (hhi i)

/-- The finite-dimensional determinant calculation. -/
theorem integral_finiteDensity_sq (δ : ι → ℝ)
    (hlo : ∀ i, -1 < δ i) (hhi : ∀ i, δ i < 1) :
    (∫ x, finiteDensity δ x ^ 2 ∂Measure.pi (fun _ : ι => gaussianReal 0 1)) =
      ∏ i, (Real.sqrt (1 - δ i ^ 2))⁻¹ := by
  simp_rw [finiteDensity_sq]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => density (δ i) x ^ 2)]
  exact Finset.prod_congr rfl fun i _ => integral_density_sq (hlo i) (hhi i)

/-- The logarithm of the determinant is controlled by the squared
Hilbert–Schmidt size, with no cost proportional to the dimension alone. -/
theorem integral_finiteDensity_sq_le (δ : ι → ℝ) (hδ : ∀ i, |δ i| ≤ 1 / 2) :
    (∫ x, finiteDensity δ x ^ 2 ∂Measure.pi (fun _ : ι => gaussianReal 0 1)) ≤
      Real.exp (∑ i, δ i ^ 2) := by
  simp_rw [finiteDensity_sq]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => density (δ i) x ^ 2),
    Real.exp_sum]
  exact Finset.prod_le_prod₀
    (fun i _ => integral_nonneg fun _ => sq_nonneg _)
    (fun i _ => integral_density_sq_le (hδ i))

/-- This is the actual Gaussian change of covariance, not merely a
formal determinant expression. -/
theorem finite_gaussian_withDensity (δ : ι → ℝ) (hδ : ∀ i, -1 < δ i) :
    Measure.pi (fun i => gaussianReal 0 ⟨1 + δ i, by linarith [hδ i]⟩) =
      (Measure.pi (fun _ : ι => gaussianReal 0 1)).withDensity
        (fun x => ENNReal.ofReal (finiteDensity δ x)) := by
  have hv (i : ι) : (⟨1 + δ i, by linarith [hδ i]⟩ : ℝ≥0) ≠ 0 := by
    exact ne_of_gt (show (0 : ℝ≥0) < ⟨1 + δ i, by linarith [hδ i]⟩ from
      by exact_mod_cast (show 0 < 1 + δ i by linarith [hδ i]))
  rw [pi_gaussianReal_eq_withDensity _ hv,
    pi_gaussianReal_eq_withDensity (fun _ : ι => 1) (fun _ => one_ne_zero),
    ← withDensity_mul _ (by fun_prop) (by
      exact (measurable_finiteDensity δ).ennreal_ofReal)]
  apply withDensity_congr_ae
  filter_upwards [] with x
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [finiteDensity, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, density_eq_likelihood (hδ i)]
  have he : (δ i : ℂ) = ((⟨1 + δ i, by linarith [hδ i]⟩ : ℝ≥0) : ℂ) - 1 := by
    simp
  rw [he]
  exact (gaussianPDF_mul_likelihood _ (hv i) (x i)).symm

end CriticalFK.P07.Gaussian

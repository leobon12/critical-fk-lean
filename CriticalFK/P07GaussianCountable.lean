import CriticalFK.P07GaussianFinite
import LFPPAnalyticity.Gaussian.GL1CountableDensity

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace CriticalFK.P07.Gaussian
open LFPPAnalyticity.GaussianLikelihood

/-- A real, nonnegative version of the countable spectral likelihood. -/
def spectralDensity (δ : ℕ → ℝ) (x : ℕ → ℝ) : ℝ :=
  ‖countableLikelihood δ 1 x‖

theorem measurable_spectralDensity (δ : ℕ → ℝ) : Measurable (spectralDensity δ) := by
  unfold spectralDensity countableLikelihood logLikelihood
  fun_prop

theorem spectralDensity_nonneg (δ : ℕ → ℝ) (x : ℕ → ℝ) :
    0 ≤ spectralDensity δ x := norm_nonneg _

theorem summable_sq {δ : ℕ → ℝ} (hδ : Summable (fun i => ‖δ i‖))
    (hb : ∀ i, |δ i| ≤ 1 / 2) : Summable (fun i => δ i ^ 2) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hδ
  intro i
  rw [Real.norm_eq_abs, ← sq_abs]
  have hp := abs_nonneg (δ i)
  nlinarith [hb i]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (X : Ω → ℕ → ℝ) (hXm : Measurable X) (hX : HasStandardGaussianCoordinates μ X)
  (δ : ℕ → ℝ) (hδ : Summable (fun i => ‖δ i‖))

include hX hδ

/-- Finite determinants converge to an actual likelihood on all coordinates. -/
theorem ae_tendsto_finiteDensity (hb : ∀ i, |δ i| ≤ 1 / 2) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n => finiteDensity (fun i : Fin n => δ i) (fun i => X ω i))
      atTop (𝓝 (spectralDensity δ (X ω))) := by
  filter_upwards [ae_summable_spectralEnvelope μ X hX δ hδ] with ω hω
  have hc (i : ℕ) : ‖(1 : ℂ) * (δ i : ℂ)‖ ≤ 1 / 2 := by simpa using hb i
  have ht := (tendsto_spectralLikelihood δ 1 (X ω) hω hc).norm
  change Tendsto _ atTop (𝓝 ‖countableLikelihood δ 1 (X ω)‖)
  convert ht using 1
  funext n
  rw [← finiteDensity_eq_spectralLikelihood _ (fun i => by
    have ha := neg_abs_le (δ i)
    linarith [hb i]), Complex.norm_real,
    Real.norm_of_nonneg (finiteDensity_nonneg _ _)]

include hXm

/-- The sharp quadratic trace bound survives the countable limit by Fatou.
The separate normalization theorem below rules out loss of mass. -/
theorem lintegral_spectralDensity_sq_le (hb : ∀ i, |δ i| ≤ 1 / 2) :
    (∫⁻ ω, ENNReal.ofReal (spectralDensity δ (X ω) ^ 2) ∂μ) ≤
      ENNReal.ofReal (Real.exp (∑' i, δ i ^ 2)) := by
  let F : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal
    (finiteDensity (fun i : Fin n => δ i) (fun i => X ω i) ^ 2)
  have hFm (n : ℕ) : Measurable (F n) := by
    exact (((measurable_finiteDensity (fun i : Fin n => δ i)).comp
      (Measurable.of_eval fun i : Fin n =>
        (measurable_pi_apply (i : ℕ)).comp hXm)).pow_const 2).ennreal_ofReal
  have hbound (n : ℕ) : (∫⁻ ω, F n ω ∂μ) ≤
      ENNReal.ofReal (Real.exp (∑' i, δ i ^ 2)) := by
    have hi := integrable_finiteDensity_sq (fun i : Fin n => δ i)
      (fun i => by linarith [neg_abs_le (δ i), hb i])
      (fun i => by linarith [le_abs_self (δ i), hb i])
    have hi' := (hX n).integrable_comp hi
    have heq := (hX n).integral_comp
      (f := fun x => finiteDensity (fun i : Fin n => δ i) x ^ 2)
      hi.aestronglyMeasurable
    simp only [Function.comp_def] at hi' heq
    change (∫⁻ ω, ENNReal.ofReal
      (finiteDensity (fun i : Fin n => δ i) (fun i => X ω i) ^ 2) ∂μ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hi'
      (Filter.Eventually.of_forall fun _ => sq_nonneg _), heq]
    apply ENNReal.ofReal_le_ofReal
    apply (integral_finiteDensity_sq_le (fun i : Fin n => δ i) (fun i => hb i)).trans
    apply Real.exp_le_exp.mpr
    rw [Fin.sum_univ_eq_sum_range (fun i => δ i ^ 2) n]
    exact (summable_sq hδ hb).sum_le_tsum _ (fun _ _ => sq_nonneg _)
  have hlim : ∀ᵐ ω ∂μ, liminf (fun n => F n ω) atTop =
      ENNReal.ofReal (spectralDensity δ (X ω) ^ 2) := by
    filter_upwards [ae_tendsto_finiteDensity μ X hX δ hδ hb] with ω hω
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hω.pow 2)).liminf_eq
  calc
    _ = ∫⁻ ω, liminf (fun n => F n ω) atTop ∂μ :=
      lintegral_congr_ae (hlim.mono fun _ h => h.symm)
    _ ≤ liminf (fun n => ∫⁻ ω, F n ω ∂μ) atTop := lintegral_liminf_le hFm
    _ ≤ _ := liminf_le_of_frequently_le' (Filter.Eventually.of_forall hbound).frequently

/-- Normalization and the entire changed finite-coordinate Gaussian law are
proved independently of the second-moment bound. -/
theorem spectralDensity_law (hb : ∀ i, |δ i| ≤ 1 / 4) :
    IsProbabilityMeasure (μ.withDensity
      (fun ω => ENNReal.ofReal (spectralDensity δ (X ω)))) ∧
    ∀ k, HasLaw (fun ω (i : Fin k) => X ω i)
      (Measure.pi (fun i => gaussianReal 0
        ⟨1 + δ i, by linarith [neg_abs_le (δ i), hb i]⟩))
      (μ.withDensity (fun ω => ENNReal.ofReal (spectralDensity δ (X ω)))) := by
  have hc (i : ℕ) : ‖(1 : ℝ)‖ * ‖δ i‖ ≤ 1 / 4 := by simpa using hb i
  refine ⟨isProbabilityMeasure_realLikelihoodMeasure μ X hXm hX δ hδ 1 hc, ?_⟩
  intro k
  exact hasLaw_realLikelihoodMeasure_coordinates μ X hXm hX δ hδ 1 hc
    (fun i => ⟨1 + δ i, by linarith [neg_abs_le (δ i), hb i]⟩)
    (fun i => by change 1 + δ i = 1 + 1 * δ i; ring) k

end CriticalFK.P07.Gaussian

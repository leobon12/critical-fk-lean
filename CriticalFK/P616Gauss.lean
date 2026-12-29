import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi

/-! P616: series with independent standard Gaussian coefficients. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P616

variable {ι : Type} [Countable ι]

/-- Independent standard Gaussian variables. -/
def iidGauss (ι : Type) : Measure (ι → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1
instance : IsProbabilityMeasure (iidGauss ι) := by unfold iidGauss; infer_instance

theorem gauss_abs_fin : ∫⁻ x, ‖x‖ₑ ∂gaussianReal 0 1 < ⊤ :=
  (memLp_one_iff_integrable.1 (memLp_id_gaussianReal (μ := 0) (v := 1) 1)).2

/-- Summable weights give a series which converges absolutely, almost surely. -/
theorem ae_summable {b : ι → ℝ} (hb0 : ∀ i, 0 ≤ b i) (hb : Summable b) : ∀ᵐ a ∂iidGauss ι, Summable fun i => |a i| * b i := by
  have hm (i : ι) : Measurable fun a : ι → ℝ => ‖a i‖ₑ * ENNReal.ofReal (b i) := (measurable_pi_apply i).enorm.mul_const _
  have h : ∫⁻ a, ∑' i, ‖a i‖ₑ * ENNReal.ofReal (b i) ∂iidGauss ι ≠ ⊤ := by
    rw [lintegral_tsum fun i => (hm i).aemeasurable]
    have e (i : ι) : ∫⁻ a, ‖a i‖ₑ * ENNReal.ofReal (b i) ∂iidGauss ι = (∫⁻ x, ‖x‖ₑ ∂gaussianReal 0 1) * ENNReal.ofReal (b i) := by
      rw [lintegral_mul_const _ (measurable_pi_apply i).enorm]
      congr 1
      exact (measurePreserving_eval_infinitePi (fun _ : ι => gaussianReal 0 1) i).lintegral_comp measurable_enorm
    simp only [e]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top gauss_abs_fin.ne (by rw [← ENNReal.ofReal_tsum_of_nonneg hb0 hb]; exact ENNReal.ofReal_ne_top)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun i => (hm i).aemeasurable) h] with a ha
  have := ENNReal.summable_toReal ha.ne
  refine this.congr fun i => ?_
  rw [ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_ofReal (hb0 i), Real.norm_eq_abs]

/-- The characters of a finite sum. -/
theorem char_finite (c : ι → ℝ) (s : Finset ι) :
    ∫ a, Complex.exp (((∑ i ∈ s, a i * c i : ℝ) : ℂ) * Complex.I) ∂iidGauss ι = Complex.exp (-((∑ i ∈ s, c i ^ 2 : ℝ) : ℂ) / 2) := by
  have e1 (a : ι → ℝ) : Complex.exp (((∑ i ∈ s, a i * c i : ℝ) : ℂ) * Complex.I) =
      (fun x : s → ℝ => ∏ i : s, Complex.exp ((x i * c i : ℂ) * Complex.I)) (s.restrict a) := by
    rw [← Finset.sum_coe_sort s fun i => a i * c i]
    simp only [Finset.restrict]
    rw [← Complex.exp_sum, ← Finset.sum_mul]; push_cast; rfl
  simp only [e1]
  have hm : Measurable fun x : s → ℝ => ∏ i : s, Complex.exp ((x i * c i : ℂ) * Complex.I) := by fun_prop
  refine (integral_restrict_infinitePi (μ := fun _ : ι => gaussianReal 0 1) (s := s) hm.aestronglyMeasurable).trans ?_
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (f := fun (i : s) (x : ℝ) => Complex.exp ((x * c i : ℂ) * Complex.I))]
  have e2 (i : s) : ∫ x : ℝ, Complex.exp ((x * c i : ℂ) * Complex.I) ∂gaussianReal 0 1 = Complex.exp (-((c i ^ 2 : ℝ) : ℂ) / 2) := by
    have h := charFun_gaussianReal (μ := 0) (v := 1) (c i)
    rw [charFun_apply_real] at h
    rw [show (fun x : ℝ => Complex.exp ((x * c i : ℂ) * Complex.I)) = fun x : ℝ => Complex.exp (c i * x * Complex.I) from
      funext fun x => by rw [mul_comm (x : ℂ)], h]
    congr 1; push_cast; ring
  simp only [e2]
  rw [← Complex.exp_sum, ← Finset.sum_coe_sort s fun i => c i ^ 2]
  congr 1; push_cast; rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- The characters of a convergent series. -/
theorem char_series {c : ι → ℝ} {V : ℝ} (hV : HasSum (fun i => c i ^ 2) V) {S : (ι → ℝ) → ℝ}
    (hS : ∀ᵐ a ∂iidGauss ι, HasSum (fun i => a i * c i) (S a)) :
    ∫ a, Complex.exp ((S a : ℂ) * Complex.I) ∂iidGauss ι = Complex.exp (-(V : ℂ) / 2) := by
  have h1 : Tendsto (fun s : Finset ι => ∫ a, Complex.exp (((∑ i ∈ s, a i * c i : ℝ) : ℂ) * Complex.I) ∂iidGauss ι) atTop
      (𝓝 (∫ a, Complex.exp ((S a : ℂ) * Complex.I) ∂iidGauss ι)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (Eventually.of_forall fun s => ?_)
      (Eventually.of_forall fun s => Eventually.of_forall fun a => (Complex.norm_exp_ofReal_mul_I _).le) (integrable_const _) ?_
    · exact (show Measurable fun a : ι → ℝ => Complex.exp (((∑ i ∈ s, a i * c i : ℝ) : ℂ) * Complex.I) by fun_prop).aestronglyMeasurable
    · filter_upwards [hS] with a ha
      exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal).mul continuous_const)).continuousAt.tendsto.comp ha
  have h2 : Tendsto (fun s : Finset ι => Complex.exp (-((∑ i ∈ s, c i ^ 2 : ℝ) : ℂ) / 2)) atTop (𝓝 (Complex.exp (-(V : ℂ) / 2))) :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg).div_const 2)).continuousAt.tendsto.comp hV
  simp only [char_finite] at h1
  exact tendsto_nhds_unique h1 h2

end CriticalFK.P616

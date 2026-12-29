import CriticalFK.P49CriticalLaw
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P49
open ST2 S01

theorem integral_bind_probability {A B : Type*} [MeasurableSpace A]
    [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]
    (P : Measure A) [IsProbabilityMeasure P] {K : A → Measure B}
    (hK : Measurable K) (hp : ∀ a, IsProbabilityMeasure (K a)) (f : B →ᵇ ℝ) :
    ∫ b, f b ∂P.bind K = ∫ a, (∫ b, f b ∂K a) ∂P := by
  let κ : Kernel A B := ⟨K, hK⟩
  let : IsMarkovKernel κ := ⟨hp⟩
  change ∫ b, f b ∂P.bind κ = _
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp (f.integrable _)]
  rfl

theorem integral_bind_density_bound {A B : Type*} [MeasurableSpace A]
    [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]
    (P : Measure A) [IsProbabilityMeasure P] {d : A → ℝ≥0∞}
    (hd : Measurable d) [IsProbabilityMeasure (P.withDensity d)]
    {K : A → Measure B} (hK : Measurable K) (hp : ∀ a, IsProbabilityMeasure (K a))
    (f : B →ᵇ ℝ) :
    |(∫ b, f b ∂(P.withDensity d).bind K) - ∫ b, f b ∂P.bind K| ≤
      ‖f‖ * ∫ a, |(d a).toReal - 1| ∂P := by
  let κ : Kernel A B := ⟨K, hK⟩
  let : IsMarkovKernel κ := ⟨hp⟩
  let F : A → ℝ := fun a => ∫ b, f b ∂K a
  have hm : Measurable F := f.continuous.stronglyMeasurable.integral_kernel (κ := κ) |>.measurable
  have hb (a : A) : ‖F a‖ ≤ ‖f‖ := by
    let := hp a
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun b => f.norm_coe_le_norm b)).trans
      (by simp)
  have hdint : ∫⁻ a, d a ∂P = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    exact measure_univ
  have hdtop : ∀ᵐ a ∂P, d a < ⊤ := ae_lt_top hd (by rw [hdint]; exact ENNReal.one_ne_top)
  have hdi : Integrable (fun a => (d a).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hd.aemeasurable (by rw [hdint]; exact ENNReal.one_ne_top)
  have hFi : Integrable F P := integrable_const ‖f‖ |>.mono' hm.aestronglyMeasurable
    (ae_of_all _ hb)
  have hprod : Integrable (fun a => (d a).toReal * F a) P :=
    (hdi.mul_const ‖f‖).mono' (hd.ennreal_toReal.mul hm).aestronglyMeasurable
      (ae_of_all _ fun a => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hb a) ENNReal.toReal_nonneg)
  rw [integral_bind_probability _ hK hp, integral_bind_probability _ hK hp]
  change |(∫ a, F a ∂P.withDensity d) - ∫ a, F a ∂P| ≤ _
  rw [integral_withDensity_eq_integral_toReal_smul hd hdtop]
  simp only [smul_eq_mul]
  rw [← integral_sub hprod hFi]
  calc
    |∫ a, (d a).toReal * F a - F a ∂P| ≤
        ∫ a, ‖f‖ * |(d a).toReal - 1| ∂P := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le
        (((hdi.sub (integrable_const 1)).abs).const_mul ‖f‖)
      filter_upwards [] with a
      rw [← sub_one_mul, norm_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hb a) (abs_nonneg _)).trans_eq (mul_comm _ _)
    _ = _ := integral_const_mul _ _

end CriticalFK.P49

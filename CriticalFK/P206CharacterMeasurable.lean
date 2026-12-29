import CriticalFK.P206GaussianLimit
import IGBlueprint.Lib.N21_3Quart

/-! Measurability is forced by finite-window Gaussian prescriptions. This
also covers formulas whose means were defined by noncanonical choices. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P206

theorem gaussian_character_power (a v : ℝ) (n : ℕ) :
    charGaussian (a / (n + 1)) (v / (n + 1) ^ 2) ^ (n + 1) *
      (‖charGaussian (a / (n + 1)) (v / (n + 1) ^ 2)‖ : ℂ) ^ (n * (n + 1)) =
        charGaussian a v := by
  rw [Lib.N21_3.norm_charGaussian_cm, Complex.ofReal_exp]
  unfold charGaussian
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity)
  field_simp
  <;> ring

/-- Small frequencies have nonzero average near the total mass. Hence
their Gaussian formulas are integrable, even if measurability was not
part of the hypotheses. Powers recover every other frequency. -/
theorem gaussian_parameters_measurable
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F a v : Ω → ℝ} (hF : AEMeasurable F μ)
    (h : ∀ c : ℝ, (∫ x, cis (c * F x) ∂μ) =
      ∫ x, charGaussian (c * a x) (c ^ 2 * v x) ∂μ) :
    AEMeasurable a μ ∧ AEMeasurable v μ := by
  have hm : ∀ c : ℝ, AEStronglyMeasurable
      (fun x => charGaussian (c * a x) (c ^ 2 * v x)) μ := by
    intro c
    let t : ℕ → ℝ := fun n => c / ((n : ℝ) + 1)
    have ht : Tendsto t atTop (𝓝 0) := by
      simpa only [mul_zero, mul_one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c)
    have hlim : Tendsto (fun n => ∫ x, cis (t n * F x) ∂μ) atTop (𝓝 (1 : ℂ)) := by
      have hi := tendsto_integral_of_dominated_convergence
        (F := fun n x => cis (t n * F x)) (f := fun _ => (1 : ℂ))
        (fun _ : Ω => (1 : ℝ))
        (fun n => ((by unfold cis; fun_prop : Continuous cis).measurable.comp_aemeasurable
          (hF.const_mul (t n))).aestronglyMeasurable)
        (integrable_const 1)
        (fun n => ae_of_all _ fun x => by
          change ‖Complex.exp ((t n * F x : ℝ) * Complex.I)‖ ≤ 1
          rw [Complex.norm_exp_ofReal_mul_I])
        (ae_of_all μ fun x => by
          have hx : Tendsto (fun n => t n * F x) atTop (𝓝 (0 : ℝ)) := by
            simpa only [zero_mul] using ht.mul_const (F x)
          have hc := (show Continuous cis by unfold cis; fun_prop).continuousAt.tendsto.comp hx
          change Tendsto (fun n => cis (t n * F x)) atTop (𝓝 (cis 0)) at hc
          simpa only [cis, Complex.ofReal_zero, zero_mul, Complex.exp_zero] using hc)
      simpa using hi
    have hev : ∀ᶠ n in atTop, (∫ x, cis (t n * F x) ∂μ) ≠ 0 :=
      hlim.eventually (isOpen_ne.mem_nhds (by norm_num))
    obtain ⟨n, hn⟩ := hev.exists
    have hg : AEStronglyMeasurable (fun x =>
        charGaussian (t n * a x) (t n ^ 2 * v x)) μ :=
      (Integrable.of_integral_ne_zero (by rwa [← h (t n)])).aestronglyMeasurable
    have hp := (hg.pow (n + 1)).mul
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hg.norm).pow (n * (n + 1)))
    convert hp using 1
    funext x
    have he := gaussian_character_power (c * a x) (c ^ 2 * v x) n
    have e1 : t n * a x = c * a x / ((n : ℝ) + 1) := by dsimp [t]; ring
    have e2 : t n ^ 2 * v x = c ^ 2 * v x / ((n : ℝ) + 1) ^ 2 := by
      dsimp [t]; rw [div_pow]; ring
    change charGaussian (c * a x) (c ^ 2 * v x) =
      charGaussian (t n * a x) (t n ^ 2 * v x) ^ (n + 1) *
        (‖charGaussian (t n * a x) (t n ^ 2 * v x)‖ : ℂ) ^ (n * (n + 1))
    rw [e1, e2]
    exact he.symm
  exact ⟨(Lib.N21_3.aestronglyMeasurable_sub_of_charGaussian hm).1.aemeasurable,
    (Lib.N21_3.aestronglyMeasurable_sub_of_charGaussian hm).2.aemeasurable⟩

end CriticalFK.P206

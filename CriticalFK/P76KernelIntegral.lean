import CriticalFK.P76KernelSeries
import CriticalFK.P76WeakResolvent

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology BigOperators

namespace CriticalFK.P76
open F10

def weightedMoment (μ : Measure ℝ) (u ρ : ℝ → ℝ) (p : ℕ) : ℝ :=
  ∫ y, u y^p*ρ y ∂μ

lemma weightedMoment_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    {u ρ : ℝ → ℝ} {M : ℝ} (hu : Measurable u) (hρ : Measurable ρ)
    (hub : ∀ y, |u y| ≤ 1) (hM : ∀ y, ‖ρ y‖ ≤ M) (p : ℕ) :
    Integrable (fun y => u y^p*ρ y) μ := by
  apply (integrable_const M).mono' ((hu.pow_const p).mul hρ).aestronglyMeasurable
  exact Eventually.of_forall (fun y => by
    dsimp only [Pi.mul_apply]
    rw [norm_mul, norm_pow, Real.norm_eq_abs]
    calc
      _ ≤ 1*M := mul_le_mul (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hub y) p)
        (hM y) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _)

theorem hasSum_reflected_moments (μ : Measure ℝ) [IsFiniteMeasure μ]
    {u ρ : ℝ → ℝ} {r M : ℝ} (hu : Measurable u) (hρ : Measurable ρ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hub : ∀ y, |u y| ≤ r)
    (hM : ∀ y, ‖ρ y‖ ≤ M) (p : ℕ) :
    HasSum (fun z : ℕ × ℕ => (nbKernel z.1 z.2 : ℝ)*
      weightedMoment μ u ρ (p+z.1)*weightedMoment μ u ρ z.2)
      (∫ z : ℝ × ℝ, (u z.1^p*ρ z.1*ρ z.2)/(2-u z.1-u z.2) ∂μ.prod μ) := by
  let F : (ℕ × ℕ) → (ℝ × ℝ) → ℝ := fun n z =>
    (nbKernel n.1 n.2 : ℝ)*((u z.1^(p+n.1)*ρ z.1)*(u z.2^n.2*ρ z.2))
  let bound : (ℕ × ℕ) → (ℝ × ℝ) → ℝ := fun n _ =>
    ((nbKernel n.1 n.2 : ℝ)*r^n.1)*M^2
  have hM0 : 0 ≤ M := (norm_nonneg (ρ 0)).trans (hM 0)
  have hub1 (y : ℝ) : |u y| ≤ 1 := (hub y).trans hr1.le
  have hpbound (z : ℝ × ℝ) : ‖u z.1^p*ρ z.1*ρ z.2‖ ≤ M^2 := by
    rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs]
    calc
      _ ≤ (1*M)*M := mul_le_mul
        (mul_le_mul (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hub1 z.1) p)
          (hM z.1) (norm_nonneg _) zero_le_one)
        (hM z.2) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsum := hasSum_integral_of_dominated_convergence (μ := μ.prod μ) (F := F)
    (f := fun z => (u z.1^p*ρ z.1*ρ z.2)/(2-u z.1-u z.2)) bound
    (fun n => by
      dsimp [F]
      exact (measurable_const.mul ((((hu.comp measurable_fst).pow_const _).mul
        (hρ.comp measurable_fst)).mul (((hu.comp measurable_snd).pow_const _).mul
        (hρ.comp measurable_snd)))).aestronglyMeasurable)
    (fun n => Eventually.of_forall (fun z => by
      have he : F n z = ((nbKernel n.1 n.2 : ℝ)*u z.1^n.1*u z.2^n.2)*
          (u z.1^p*ρ z.1*ρ z.2) := by dsimp [F]; rw [pow_add]; ring
      rw [he, norm_mul]
      exact mul_le_mul (kernel_term_norm_le (hub z.1) (hub1 z.2) _ _) (hpbound z)
        (norm_nonneg _) (mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hr0 _))))
    (Eventually.of_forall (fun _ => (summable_kernel_majorant hr0 hr1).mul_right (M^2)))
    (by dsimp [bound]; exact integrable_const _)
    (Eventually.of_forall (fun z => by
      have h := (hasSum_kernel_series ((hub z.1).trans_lt hr1) ((hub z.2).trans_lt hr1)).mul_right
        (u z.1^p*ρ z.1*ρ z.2)
      convert! h using 1
      · funext n
        dsimp [F]
        rw [pow_add]
        ring
      · ring))
  have he (n : ℕ × ℕ) : (∫ z, F n z ∂μ.prod μ) = (nbKernel n.1 n.2 : ℝ)*
      weightedMoment μ u ρ (p+n.1)*weightedMoment μ u ρ n.2 := by
    dsimp [F, weightedMoment]
    rw [integral_const_mul, integral_prod_mul (fun y => u y^(p+n.1)*ρ y)
      (fun y => u y^n.2*ρ y)]
    ring
  simpa only [he] using hsum

end CriticalFK.P76

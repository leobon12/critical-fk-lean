import CriticalFK.F10LoopKernel
import Mathlib.MeasureTheory.Integral.Prod

/-! Integration against the normalized spectral density. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace CriticalFK.F10

def diskAverage (f : ℝ → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, diskDensity u * f u

theorem diskAverage_const (c : ℝ) : diskAverage (fun _ => c) = c := by
  simp [diskAverage, intervalIntegral.integral_mul_const, diskDensity_integral]

theorem diskAverage_integrable {f : ℝ → ℝ} {M : ℝ} (hf : Measurable f)
    (hM : ∀ u ∈ Ioc (0 : ℝ) 1, |f u| ≤ M) :
    IntervalIntegrable (fun u => diskDensity u * f u) volume 0 1 := by
  apply IntervalIntegrable.mono_fun (diskDensity_continuous.intervalIntegrable 0 1 |>.mul_const M)
    ((diskDensity_continuous.measurable.mul hf).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
  have hd := diskDensity_nonneg ⟨hu.1.le, hu.2⟩
  simpa only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hd] using
    (mul_le_mul_of_nonneg_left (hM u hu) hd).trans (le_abs_self _)

theorem diskAverage_abs_le {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ u ∈ Ioc (0 : ℝ) 1, |f u| ≤ M) : |diskAverage f| ≤ M := by
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (by norm_num : (0 : ℝ) ≤ 1)
    (f := fun u => diskDensity u * f u) (g := fun u => diskDensity u * M)
    (by
      filter_upwards [] with u hu
      have hd := diskDensity_nonneg ⟨hu.1.le, hu.2⟩
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd] using
        mul_le_mul_of_nonneg_left (hM u hu) hd)
    (diskDensity_continuous.intervalIntegrable 0 1 |>.mul_const M)
  simpa [diskAverage, intervalIntegral.integral_mul_const, diskDensity_integral] using h

theorem diskAverage_congr {f g : ℝ → ℝ}
    (h : ∀ u ∈ Ioc (0 : ℝ) 1, f u = g u) : diskAverage f = diskAverage g := by
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
  by_cases hu0 : u = 0
  · subst u; simp [diskDensity]
  · change diskDensity u * f u = diskDensity u * g u
    rw [h u ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), hu.2⟩]

theorem diskAverage_add {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun u => diskDensity u * f u) volume 0 1)
    (hg : IntervalIntegrable (fun u => diskDensity u * g u) volume 0 1) :
    diskAverage (fun u => f u + g u) = diskAverage f + diskAverage g := by
  simp only [diskAverage, mul_add]
  exact intervalIntegral.integral_add hf hg

theorem diskAverage_sub {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun u => diskDensity u * f u) volume 0 1)
    (hg : IntervalIntegrable (fun u => diskDensity u * g u) volume 0 1) :
    diskAverage (fun u => f u - g u) = diskAverage f - diskAverage g := by
  simp only [diskAverage, mul_sub]
  exact intervalIntegral.integral_sub hf hg

theorem diskAverage_smul (c : ℝ) (f : ℝ → ℝ) :
    diskAverage (fun u => c * f u) = c * diskAverage f := by
  simp only [diskAverage, show ∀ u, diskDensity u * (c * f u) =
    c * (diskDensity u * f u) by intro u; ring, intervalIntegral.integral_const_mul]

theorem diskAverage_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (fun u => diskDensity u * f i u) volume 0 1) :
    diskAverage (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, diskAverage (f i) := by
  simp only [diskAverage, Finset.mul_sum]
  exact intervalIntegral.integral_finsetSum hf

theorem diskAverage_measurable {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) : Measurable (fun u => diskAverage (f u)) := by
  simp only [diskAverage, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact ((diskDensity_continuous.measurable.comp measurable_snd).mul hf).stronglyMeasurable
    |>.integral_prod_right |>.measurable

theorem loopKernel_measurable {f d : ℝ → ℝ} (hf : Measurable f) (hd : Measurable d) :
    Measurable (Function.uncurry (loopKernel f d)) := by
  unfold Function.uncurry loopKernel loopSlope
  exact ((hd.comp measurable_fst).neg.ite (measurableSet_eq_fun measurable_fst measurable_snd)
    (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).div
      (measurable_snd.sub measurable_fst))).add
    (((hf.comp measurable_fst).add (hf.comp measurable_snd)).div
      (measurable_fst.add measurable_snd))

end CriticalFK.F10

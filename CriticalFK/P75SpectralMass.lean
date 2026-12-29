import CriticalFK.F10SpectralAsymptotic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Real MeasureTheory Set
open scoped Topology
namespace CriticalFK.P75
open F10

lemma spectral_base_abs_lt_one {a u : ℝ} (ha : 0 < a) (ha2 : a < 2)
    (hu : u ∈ Ioc (0 : ℝ) 1) : |1-a*u| < 1 := by
  rw [abs_lt]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hu.2 ha.le]
  · nlinarith [mul_pos ha hu.1]

lemma spectral_geometric_integrable {a : ℝ} (ha : 0 < a) (ha2 : a < 2) :
    IntervalIntegrable (fun u => diskDensity u / (1-|1-a*u|)) volume 0 1 := by
  have hbound : IntervalIntegrable
      (fun u => (2/a)*diskLogKernel u + (1/(2-a))*diskDensity u) volume 0 1 :=
    (diskLogKernel_intervalIntegrable.const_mul _).add
      ((diskDensity_continuous.intervalIntegrable 0 1).const_mul _)
  apply hbound.mono_fun'
  · exact (diskDensity_continuous.measurable.div
      (by fun_prop : Measurable (fun u : ℝ => 1-|1-a*u|))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le zero_le_one] at hu
    have hd := diskDensity_nonneg ⟨hu.1.le, hu.2⟩
    have hl := diskLogKernel_nonneg hu.1 hu.2
    have hden : 0 < 1-|1-a*u| := sub_pos.mpr (spectral_base_abs_lt_one ha ha2 hu)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hd hden.le)]
    by_cases hp : 0 ≤ 1-a*u
    · rw [abs_of_nonneg hp]
      have he : diskDensity u / (1-(1-a*u)) = (2/a)*diskLogKernel u := by
        unfold diskDensity
        rw [show 1-(1-a*u) = a*u by ring]
        field_simp [ha.ne', hu.1.ne']
      rw [he]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) hd)
    · rw [abs_of_neg (lt_of_not_ge hp)]
      have hle : diskDensity u / (1- -(1-a*u)) ≤ diskDensity u / (2-a) := by
        apply div_le_div_of_nonneg_left hd (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hu.2 ha.le]
      calc
        _ ≤ diskDensity u / (2-a) := hle
        _ = (1/(2-a))*diskDensity u := by ring
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by positivity) hl)

/-- Absolute summability is proved before integrating the signed geometric series. -/
theorem spectralMoment_hasSum {a : ℝ} (ha : 0 < a) (ha2 : a < 2) :
    HasSum (spectralMoment a) (π/a) := by
  let H : ℕ → ℝ → ℝ := fun n u => diskDensity u * (1-a*u)^n
  let B : ℕ → ℝ → ℝ := fun n u => diskDensity u * |1-a*u|^n
  have hsum (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :
      HasSum (fun n => B n u) (diskDensity u / (1-|1-a*u|)) := by
    have h := (hasSum_geometric_of_norm_lt_one (ξ := |1-a*u|)
      (by simpa using spectral_base_abs_lt_one ha ha2 hu)).mul_left (diskDensity u)
    simpa [B, div_eq_mul_inv] using h
  have hi : IntervalIntegrable (fun u => ∑' n, B n u) volume 0 1 := by
    apply (spectral_geometric_integrable ha ha2).congr
    intro u hu
    rw [uIoc_of_le zero_le_one] at hu
    exact (hsum u hu).tsum_eq.symm
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := (0 : ℝ)) (b := 1) (μ := volume) (F := H)
    (f := fun u => (2/a)*diskLogKernel u) B
    (fun n => ((diskDensity_continuous.mul (by fun_prop)).aestronglyMeasurable))
    (by
      intro n
      filter_upwards with u hu
      rw [uIoc_of_le zero_le_one] at hu
      dsimp [H, B]
      simp only [abs_mul, abs_pow,
        abs_of_nonneg (diskDensity_nonneg ⟨hu.1.le, hu.2⟩), le_refl])
    (by
      filter_upwards with u hu
      rw [uIoc_of_le zero_le_one] at hu
      exact (hsum u hu).summable)
    hi
    (by
      filter_upwards with u hu
      rw [uIoc_of_le zero_le_one] at hu
      have hg := (hasSum_geometric_of_norm_lt_one
        (by simpa only [Real.norm_eq_abs] using spectral_base_abs_lt_one ha ha2 hu)).mul_left
          (diskDensity u)
      convert! hg using 1
      unfold diskDensity
      rw [show 1-(1-a*u) = a*u by ring]
      field_simp [ha.ne', hu.1.ne']
      <;> ring)
  rw [intervalIntegral.integral_const_mul, diskLogKernel_integral] at h
  convert! h using 1
  ring

theorem criticalMoment_hasSum : HasSum criticalMoment 2 := by
  have h := spectralMoment_hasSum
    (by positivity : 0 < π/2) (by linarith [pi_lt_four] : π/2 < 2)
  have he : π / (π/2) = (2 : ℝ) := by field_simp
  rw [he] at h
  exact h

end CriticalFK.P75

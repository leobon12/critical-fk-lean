import CriticalFK.S03DefsAnalytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.P76

lemma sqrt_coordinate_mem {a b q t : ℝ} (hab : a ≤ b) (hbq : b < q)
    (ht : t ∈ Icc ((q-b)^2) ((q-a)^2)) : q - sqrt t ∈ Icc a b := by
  have hqa : 0 ≤ q-a := by linarith
  have hqb : 0 ≤ q-b := by linarith
  have hlo := sqrt_le_sqrt ht.1
  have hhi := sqrt_le_sqrt ht.2
  rw [sqrt_sq hqb] at hlo
  rw [sqrt_sq hqa] at hhi
  constructor <;> linarith

lemma sqrt_coordinate_mem_open {a b q t : ℝ} (hab : a < b) (hbq : b < q)
    (ht : t ∈ Ioo ((q-b)^2) ((q-a)^2)) : q - sqrt t ∈ Ioo a b := by
  have hqa : 0 ≤ q-a := by linarith
  have hqb : 0 ≤ q-b := by linarith
  have hlo := sqrt_lt_sqrt (sq_nonneg (q-b)) ht.1
  have hhi := sqrt_lt_sqrt ((sq_nonneg (q-b)).trans ht.1.le) ht.2
  rw [sqrt_sq hqb] at hlo
  rw [sqrt_sq hqa] at hhi
  constructor <;> linarith

lemma square_coordinate_order {a b q : ℝ} (hab : a < b) (hbq : b < q) :
    0 < (q-b)^2 ∧ (q-b)^2 < (q-a)^2 := by
  constructor
  · exact sq_pos_of_pos (sub_pos.mpr hbq)
  · nlinarith [sq_nonneg (b-a), mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbq)]

/-- The reversed square-root substitution, with the exact Jacobian. -/
lemma integral_sqrt_coordinate {a b q : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hbq : b < q) (hf : ContinuousOn f (Icc a b)) :
    (∫ y in a..b, f y) =
      ∫ t in (q-b)^2..(q-a)^2, f (q-sqrt t) / (2*sqrt t) := by
  have hqa : 0 ≤ q-a := by linarith
  have hqb : 0 ≤ q-b := by linarith
  have hAB : (q-b)^2 ≤ (q-a)^2 := by nlinarith
  have hp : ∀ t ∈ uIcc ((q-b)^2) ((q-a)^2), 0 < t := by
    rw [uIcc_of_le hAB]
    intro t ht
    exact (sq_pos_of_pos (sub_pos.mpr hbq)).trans_le ht.1
  have hd : ∀ t ∈ uIcc ((q-b)^2) ((q-a)^2),
      HasDerivAt (fun s : ℝ => q-sqrt s) (-(1/(2*sqrt t))) t := by
    intro t ht
    exact (hasDerivAt_sqrt (hp t ht).ne').const_sub q
  have hdc : ContinuousOn (fun t : ℝ => -(1/(2*sqrt t)))
      (uIcc ((q-b)^2) ((q-a)^2)) := by
    apply ContinuousOn.neg
    exact continuousOn_const.div (continuousOn_const.mul continuous_sqrt.continuousOn)
      (fun t ht => mul_ne_zero (by norm_num) (sqrt_pos.mpr (hp t ht)).ne')
  have hfc : ContinuousOn f
      ((fun t : ℝ => q-sqrt t) '' uIcc ((q-b)^2) ((q-a)^2)) := by
    apply hf.mono
    rintro _ ⟨t, ht, rfl⟩
    exact sqrt_coordinate_mem hab hbq (by simpa only [uIcc_of_le hAB] using ht)
  have h := intervalIntegral.integral_comp_mul_deriv' hd hdc hfc
  simp only [Function.comp_def, sqrt_sq hqb, sqrt_sq hqa,
    sub_sub_cancel, mul_neg, mul_one_div, intervalIntegral.integral_neg] at h
  rw [intervalIntegral.integral_symm (f := f) (μ := volume) a b] at h
  linarith

lemma transformed_continuous {a b q : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hbq : b < q) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun t => f (q-sqrt t)) (Icc ((q-b)^2) ((q-a)^2)) := by
  exact hf.comp (continuous_const.sub continuous_sqrt).continuousOn
    (fun _ ht => sqrt_coordinate_mem hab hbq ht)

lemma transformed_contDiff {a b q : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hbq : b < q) (hf : ContDiffOn ℝ 1 f (Ioo a b)) :
    ContDiffOn ℝ 1 (fun t => f (q-sqrt t)) (Ioo ((q-b)^2) ((q-a)^2)) := by
  apply hf.comp
  · apply contDiffOn_const.sub
    apply contDiffOn_id.sqrt
    intro t ht
    exact ne_of_gt ((square_coordinate_order hab hbq).1.trans ht.1)
  · exact fun _ ht => sqrt_coordinate_mem_open hab hbq ht

end CriticalFK.P76

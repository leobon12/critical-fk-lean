import CriticalFK.F03Definitions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma angleAverage_const (k : ℝ) : angleAverage (fun _ => k) = k := by
  simp only [angleAverage, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

lemma angleAverage_mul (k : ℝ) (f : ℝ → ℝ) :
    angleAverage (fun θ => k * f θ) = k * angleAverage f := by
  simp only [angleAverage, intervalIntegral.integral_const_mul]
  ring

lemma angleAverage_div (f : ℝ → ℝ) (k : ℝ) :
    angleAverage (fun θ => f θ / k) = angleAverage f / k := by
  simp only [angleAverage, intervalIntegral.integral_div]
  ring

lemma angleAverage_congr {f g : ℝ → ℝ} (h : ∀ θ ∈ Icc 0 (π / 2), f θ = g θ) :
    angleAverage f = angleAverage g := by
  unfold angleAverage
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
  exact h

lemma angleAverage_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ ∈ Icc 0 (π / 2), f θ ≤ g θ) : angleAverage f ≤ angleAverage g := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0 : ℝ) ≤ 2 / π)
  exact intervalIntegral.integral_mono_on (by positivity)
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

lemma arcSqrt_continuous (A B : ℝ) : Continuous (arcSqrt A B) := by
  unfold arcSqrt
  fun_prop

lemma arcSqrt_sq {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (θ : ℝ) :
    arcSqrt A B θ ^ 2 = A * cos θ ^ 2 + B * sin θ ^ 2 := by
  exact sq_sqrt (add_nonneg (mul_nonneg hA (sq_nonneg _))
    (mul_nonneg (hA.trans hAB) (sq_nonneg _)))

lemma arcSqrt_lower {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (θ : ℝ) :
    sqrt A ≤ arcSqrt A B θ := by
  apply sqrt_le_sqrt
  have ht := cos_sq_add_sin_sq θ
  nlinarith [mul_nonneg (sub_nonneg.mpr hAB) (sq_nonneg (sin θ))]

lemma arcSqrt_upper {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (θ : ℝ) :
    arcSqrt A B θ ≤ sqrt B := by
  apply sqrt_le_sqrt
  have ht := cos_sq_add_sin_sq θ
  nlinarith [mul_nonneg (sub_nonneg.mpr hAB) (sq_nonneg (cos θ))]

lemma arcSqrt_pos {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (θ : ℝ) :
    0 < arcSqrt A B θ :=
  (sqrt_pos.mpr hA).trans_le (arcSqrt_lower hA.le hAB θ)

lemma arcSqrt_inv_continuous {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    Continuous (fun θ => 1 / arcSqrt A B θ) :=
  continuous_const.div (arcSqrt_continuous A B) (fun θ => ne_of_gt (arcSqrt_pos hA hAB θ))

theorem moment_two {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    moment A B 2 = (A + B) / 2 := by
  unfold moment
  have heq : angleAverage (fun θ => arcSqrt A B θ ^ (2 : ℤ)) =
      angleAverage (fun θ => A * cos θ ^ 2 + B * sin θ ^ 2) := by
    apply angleAverage_congr
    intro θ _
    simpa using arcSqrt_sq hA hAB θ
  rw [heq]
  unfold angleAverage
  have hcos : IntervalIntegrable (fun θ => A * cos θ ^ 2) volume 0 (π / 2) :=
    (by fun_prop : Continuous (fun θ => A * cos θ ^ 2)).intervalIntegrable _ _
  have hsin : IntervalIntegrable (fun θ => B * sin θ ^ 2) volume 0 (π / 2) :=
    (by fun_prop : Continuous (fun θ => B * sin θ ^ 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hcos hsin]
  simp only [intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq,
    cos_pi_div_two, sin_pi_div_two, sin_zero, cos_zero]
  field_simp
  ring

theorem h_symmetrization {A B u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (hPolynomial A B u + hPolynomial A B v) / (u + v) =
      -u ^ 2 + u * v - v ^ 2 + (A + B) - A * B / (u * v) := by
  unfold hPolynomial
  field_simp
  ring

lemma arcSqrt_scale {A B : ℝ} (hB : 0 < B) (θ : ℝ) :
    arcSqrt A B θ = sqrt B * arcSqrt (A / B) 1 θ := by
  unfold arcSqrt
  rw [← sqrt_mul hB.le]
  congr 1
  field_simp

theorem scaled_moments {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    moment A B 1 = sqrt B * Jplus (A / B) ∧
    moment A B (-1) = Jminus (A / B) / sqrt B := by
  have hB := hA.trans hAB
  constructor
  · simp only [moment, zpow_one, Jplus]
    rw [← angleAverage_mul]
    exact angleAverage_congr (fun θ _ => arcSqrt_scale hB θ)
  · simp only [moment, zpow_neg_one, Jminus]
    rw [← angleAverage_div]
    apply angleAverage_congr
    intro θ _
    rw [arcSqrt_scale hB θ]
    simp [div_eq_mul_inv, mul_comm]

lemma mean_upper {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    moment A B 1 ≤ sqrt B := by
  simp only [moment, zpow_one]
  rw [← angleAverage_const (sqrt B)]
  exact angleAverage_mono (arcSqrt_continuous A B) continuous_const
    (fun θ _ => arcSqrt_upper hA hAB θ)

lemma inverse_mean_lower {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    1 / sqrt B ≤ moment A B (-1) := by
  simp only [moment, zpow_neg_one, ← one_div]
  rw [← angleAverage_const (1 / sqrt B)]
  apply angleAverage_mono continuous_const
    (arcSqrt_inv_continuous hA hAB.le)
  intro θ _
  exact one_div_le_one_div_of_le (arcSqrt_pos hA hAB.le θ)
    (arcSqrt_upper hA.le hAB.le θ)

theorem lower_endpoint_bound {A B c : ℝ} (hA : 0 < A) (hAB : A < B)
    (hnorm : c ^ 2 - A * B * moment A B (-1) ^ 2 = 8) :
    A ≤ c ^ 2 - 8 := by
  have hB := hA.trans hAB
  have hb := sqrt_pos.mpr hB
  have hi := inverse_mean_lower hA hAB
  have him : 0 < moment A B (-1) := (one_div_pos.mpr hb).trans_le hi
  have hm : 1 ≤ sqrt B * moment A B (-1) := by
    simpa only [mul_comm] using (div_le_iff₀ hb).mp hi
  have hs := sq_sqrt hB.le
  have hsq : 1 ≤ B * moment A B (-1) ^ 2 := by nlinarith [sq_nonneg (sqrt B * moment A B (-1) - 1)]
  nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hsq)]

theorem elliptic_equations {A B c : ℝ} (hA : 0 < A) (hAB : A < B)
    (hc : 0 < c) (hmean : moment A B 1 = c)
    (hnorm : c ^ 2 - A * B * moment A B (-1) ^ 2 = 8) :
    sqrt B = c / Jplus (A / B) ∧
    1 - 8 / c ^ 2 = (A / B) * (Jminus (A / B) / Jplus (A / B)) ^ 2 := by
  have hB := hA.trans hAB
  have hb := sqrt_pos.mpr hB
  obtain ⟨hm, hi⟩ := scaled_moments hA hAB
  have hj : Jplus (A / B) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hm
    linarith
  constructor
  · apply (eq_div_iff hj).mpr
    exact hm.symm.trans hmean
  · rw [hi] at hnorm
    have hs := sq_sqrt hB.le
    have hm' : sqrt B * Jplus (A / B) = c := hm.symm.trans hmean
    have hp : B * Jplus (A / B) ^ 2 = c ^ 2 := by
      rw [← hm', mul_pow, hs]
    have hn : c ^ 2 - 8 = A * Jminus (A / B) ^ 2 := by
      have he : A * B * (Jminus (A / B) / sqrt B) ^ 2 =
          A * Jminus (A / B) ^ 2 := by
        rw [div_pow, hs]
        field_simp
      rw [he] at hnorm
      linarith
    calc
      1 - 8 / c ^ 2 = (c ^ 2 - 8) / c ^ 2 := by field_simp
      _ = (A * Jminus (A / B) ^ 2) / (B * Jplus (A / B) ^ 2) := by rw [hn, hp]
      _ = _ := by field_simp

theorem critical_endpoint_gap : -cStar < cStar * (1 - π / 2) := by
  have hc : 0 < cStar := sqrt_pos.mpr (by norm_num)
  have hp := pi_lt_four
  nlinarith [mul_pos hc (sub_pos.mpr hp)]

end CriticalFK.F03

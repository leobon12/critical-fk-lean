import CriticalFK.F10FloorWeights
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace CriticalFK.F14
open Real Set Filter MeasureTheory
open scoped Topology

/-- Logarithmic test for the reflected symmetric Cauchy jump. -/
noncomputable def reflectedLog (t : ℝ) : ℝ := log (1 + t) + log (1 - t)

lemma reflectedLog_zero : reflectedLog 0 = 0 := by simp [reflectedLog]

lemma reflectedLog_eq {t : ℝ} (hp : 1 + t ≠ 0) (hm : 1 - t ≠ 0) :
    reflectedLog t = log (1 - t ^ 2) := by
  rw [reflectedLog, ← log_mul hp hm]
  congr 1
  ring

lemma reflectedLog_measurable : Measurable reflectedLog := by
  unfold reflectedLog
  fun_prop

lemma reflectedLog_continuousAt {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≠ 1) :
    ContinuousAt reflectedLog t := by
  have hp : 1 + t ≠ 0 := by linarith
  have hm : 1 - t ≠ 0 := by intro h; apply ht1; linarith
  exact (Real.continuousAt_log hp |>.comp (continuousAt_const.add continuousAt_id)).add
    (Real.continuousAt_log hm |>.comp (continuousAt_const.sub continuousAt_id))

lemma reflectedLog_quadratic {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |reflectedLog t| ≤ 2 * t ^ 2 := by
  have hx : 0 < 1 - t ^ 2 := by nlinarith
  rw [reflectedLog_eq (by linarith) (by linarith),
    abs_of_nonpos (log_nonpos hx.le (by nlinarith))]
  have h := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at h
  apply h.trans
  apply (mul_le_mul_iff_of_pos_right hx).mp
  rw [sub_mul, inv_mul_cancel₀ hx.ne', one_mul]
  have hsq : t ^ 2 ≤ 1 / 4 := by nlinarith
  have hprod := mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 2 * t ^ 2 by linarith)
  nlinarith

lemma abs_log_small_bound {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    |log x| ≤ 2 * x ^ (-(1 / 2 : ℝ)) := by
  have h := log_le_rpow_div (inv_nonneg.mpr hx.le) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [log_inv, inv_rpow hx.le] at h
  rw [abs_of_nonpos (log_nonpos hx.le hx1), rpow_neg hx.le]
  linarith

lemma reflectedLog_middle_bound {t : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 2) (ht1 : t ≠ 1) :
    |reflectedLog t| ≤ log 3 + 2 * |1 - t| ^ (-(1 / 2 : ℝ)) := by
  have hx : 0 < |1 - t| := abs_pos.mpr (by intro h; apply ht1; linarith)
  have hx1 : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ |log (1 + t)| + |log (1 - t)| := abs_add_le _ _
    _ ≤ log 3 + 2 * |1 - t| ^ (-(1 / 2 : ℝ)) := by
      apply add_le_add
      · rw [abs_of_nonneg (log_nonneg (by linarith))]
        exact log_le_log (by linarith) (by linarith)
      · rw [← log_abs (1 - t)]
        exact abs_log_small_bound hx hx1

lemma reflectedLog_far_bound {t : ℝ} (ht : 2 ≤ t) :
    |reflectedLog t| ≤ 2 * log (t + 1) := by
  have hm : log (1 - t) = log (t - 1) := by
    rw [show 1 - t = -(t - 1) by ring, log_neg_eq_log]
  have hp : 0 ≤ log (t + 1) := log_nonneg (by linarith)
  have hq : 0 ≤ log (t - 1) := log_nonneg (by linarith)
  rw [reflectedLog, hm, add_comm 1 t, abs_of_nonneg (add_nonneg hp hq)]
  have h := log_le_log (by linarith : 0 < t - 1) (by linarith : t - 1 ≤ t + 1)
  linarith

end CriticalFK.F14

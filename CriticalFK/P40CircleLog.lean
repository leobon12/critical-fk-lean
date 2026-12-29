import CriticalFK.P05WholePlane

noncomputable section
open MeasureTheory Set Filter Topology Metric LQGMetric.CircleAvg

namespace CriticalFK.P40

lemma circleAverage_lower {f : ℂ → ℝ} {z : ℂ} {r a : ℝ}
    (hf : CircleIntegrable f z r) (h : ∀ x ∈ sphere z |r|, a ≤ f x) :
    a ≤ Real.circleAverage f z r := by
  simpa only [Real.circleAverage_const] using
    Real.circleAverage_mono (circleIntegrable_const a z r) hf h

lemma circle_cov_lower_radius {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (z w : ℂ) :
    Real.log s ≤ circCov z r w s := by
  apply circleAverage_lower
    ((continuous_circLog hs.ne' w).continuousOn.circleIntegrable')
  intro x _
  rw [circLog_eq_log_max hs]
  exact Real.log_le_log hs (le_max_left _ _)

lemma circle_cov_lower_ordered {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r ≤ s) (z w : ℂ) :
    Real.log (max ‖z - w‖ s) - Real.log 2 ≤ circCov z r w s := by
  by_cases hd : ‖z - w‖ ≤ 2 * s
  · have h := Real.log_le_log (lt_max_of_lt_right hs)
      (max_le hd (by linarith : s ≤ 2 * s))
    rw [Real.log_mul (by norm_num) hs.ne'] at h
    linarith [circle_cov_lower_radius hr hs z w]
  · have hd' : 0 < ‖z - w‖ := by linarith [norm_nonneg (z - w)]
    rw [max_eq_left (by linarith : s ≤ ‖z - w‖),
      ← Real.log_div hd'.ne' (by norm_num)]
    apply circleAverage_lower
      ((continuous_circLog hs.ne' w).continuousOn.circleIntegrable')
    intro x hx
    rw [mem_sphere_iff_norm, abs_of_pos hr] at hx
    rw [circLog_eq_log_max hs]
    apply Real.log_le_log (by positivity)
    have htri : ‖z - w‖ ≤ ‖x - z‖ + ‖w - x‖ := by
      simpa only [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub z x w
    exact (by linarith : ‖z - w‖ / 2 ≤ ‖w - x‖).trans (le_max_right _ _)

lemma circle_cov_log_max {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (z w : ℂ) :
    |circCov z r w s - Real.log (max ‖z - w‖ (max r s))| ≤ Real.log 2 := by
  have hm : 0 < max ‖z - w‖ (max r s) := lt_max_of_lt_right (lt_max_of_lt_left hr)
  have hu := P05.circle_cov_upper hr hs z w
  have hmu : max s (‖z - w‖ + r) ≤ 2 * max ‖z - w‖ (max r s) := by
    have h1 := le_max_left ‖z - w‖ (max r s)
    have h2 := (le_max_left r s).trans (le_max_right ‖z - w‖ (max r s))
    have h3 := (le_max_right r s).trans (le_max_right ‖z - w‖ (max r s))
    exact max_le (by linarith) (by linarith)
  have hlog := Real.log_le_log (lt_max_of_lt_left hs) hmu
  rw [Real.log_mul (by norm_num) hm.ne'] at hlog
  have hl : Real.log (max ‖z - w‖ (max r s)) - Real.log 2 ≤ circCov z r w s := by
    rcases le_total r s with hrs | hsr
    · simpa only [max_eq_right hrs] using circle_cov_lower_ordered hr hs hrs z w
    · rw [circCov_comm hr hs, max_eq_left hsr, norm_sub_rev]
      exact circle_cov_lower_ordered hs hr hsr w z
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma ratio_sub_le_log {q : ℝ} (hq : 1 ≤ q) (hq2 : q ≤ 2) :
    q - 1 ≤ 2 * Real.log q := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 ≤ Real.log q := Real.log_nonneg hq
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hq0) hq0.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ hq0.ne'] at h
  nlinarith

lemma radius_ratio_bound {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hlo : 1 / 2 ≤ r / s) (hhi : r / s ≤ 2) :
    |r - s| / min r s ≤ 2 * |Real.log (r / s)| := by
  rcases le_total s r with hsr | hrs
  · rw [min_eq_right hsr, abs_of_nonneg (sub_nonneg.mpr hsr),
      sub_div, div_self hs.ne']
    exact (ratio_sub_le_log ((one_le_div hs).mpr hsr) hhi).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  · have hlo' : s / r ≤ 2 := by
      rw [div_le_iff₀ hr]
      rw [le_div_iff₀ hs] at hlo
      linarith
    have h := ratio_sub_le_log ((one_le_div hr).mpr hrs) hlo'
    rw [abs_sub_comm, min_eq_left hrs, abs_of_nonneg (sub_nonneg.mpr hrs),
      sub_div, div_self hr.ne']
    have he : Real.log (s / r) = -Real.log (r / s) := by
      rw [Real.log_div hs.ne' hr.ne', Real.log_div hr.ne' hs.ne']; ring
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num))

lemma circle_increment_bound {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hlo : 1 / 2 ≤ r / s) (hhi : r / s ≤ 2) (z w : ℂ) :
    incCov z r w s z r w s ≤
      4 * (‖z - w‖ / min r s + |Real.log (r / s)|) := by
  have h := incCov_self_le hr hs z w
  rw [add_div] at h
  have h' := radius_ratio_bound hr hs hlo hhi
  have : 0 ≤ ‖z - w‖ / min r s := div_nonneg (norm_nonneg _) (le_min hr.le hs.le)
  linarith

end CriticalFK.P40

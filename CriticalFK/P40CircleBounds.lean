import CriticalFK.P40GreenBound
import CriticalFK.P40LogLimit

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint LQGMetric LQGMetric.CircleAvg
open IGBlueprint.Lib

namespace CriticalFK.P40

lemma circleTest_mass {U : Window} {x : ℂ} {r : ℝ} {n : ℕ}
    (hr : 0 < r) (hx : closedBall x (r + ((n : ℝ) + 1)⁻¹) ⊆ points U) :
    (∀ z, 0 ≤ circleTest (U := U) x r n z) ∧ ∫ z, circleTest (U := U) x r n z = 1 := by
  simp_rw [N76_1Fin.circleTest_apply hr hx]
  exact ⟨N76_1Fin.circleKernel_nonneg (by positivity) _,
    N76_1Fin.integral_circleKernel (by positivity) _ _⟩

lemma circleTest_support {U : Window} {x : ℂ} {r : ℝ} {n : ℕ}
    (hr : 0 < r) (hx : closedBall x (r + ((n : ℝ) + 1)⁻¹) ⊆ points U) :
    tsupport (circleTest (U := U) x r n : ℂ → ℝ) ⊆ closedBall x (r + ((n : ℝ) + 1)⁻¹) := by
  have he : (circleTest (U := U) x r n : ℂ → ℝ) =
      N76_1CircleRead.circleKernel ((n : ℝ) + 1)⁻¹ (x, r) :=
    funext (N76_1Fin.circleTest_apply hr hx)
  rw [he]
  simpa only [abs_of_pos hr] using N76_1CircleRead.circleKernel_support
    (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹) (x, r)

lemma disk_increment_bound (a : ℂ) (R : ℝ) {x y : ℂ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hx : closedBall x r ⊆ points (S01.diskWindow a R))
    (hy : closedBall y s ⊆ points (S01.diskWindow a R))
    (hlo : 1 / 2 ≤ r / s) (hhi : r / s ≤ 2) :
    ∫ h, |quantumCircle h x r - quantumCircle h y s| ^ 2 ∂S01.diskLaw a R ≤
      4 * (‖x - y‖ / min r s + |Real.log (r / s)|) := by
  refine (le_of_tendsto_of_tendsto (disk_increment_square_limit a R hr hs hx hy)
    (tendsto_logCov_circleDiff hr hs hx hy) ?_).trans (circle_increment_bound hr hs hlo hhi x y)
  filter_upwards [N76_1Fin.eventually_ball hr hx, N76_1Fin.eventually_ball hs hy] with n hn hn'
  apply (N76_1LogCov.variance_le (disk_admissible a R) _ ?_).2
  change (∫ z, circleTest (U := S01.diskWindow a R) x r n z - circleTest y s n z) = 0
  rw [integral_sub (MoT.S03F1.integrable_test _) (MoT.S03F1.integrable_test _),
    (circleTest_mass hr hn).2, (circleTest_mass hs hn').2, sub_self]

lemma disk_circle_cov_error (a : ℂ) (R : ℝ) {J : Set ℂ} {B η : ℝ}
    (hη : 0 < η) (hJU : J ⊆ points (S01.diskWindow a R))
    (hB : ∀ u ∈ J, ∀ v ∈ J, |MoT.S03A1A.zbg a R u v| ≤ B)
    {x y : ℂ} {r s : ℝ} (hr : r ∈ Ioo (0 : ℝ) (η / 2))
    (hs : s ∈ Ioo (0 : ℝ) (η / 2)) (hx : closedBall x η ⊆ J) (hy : closedBall y η ⊆ J) :
    |cov[fun h => quantumCircle h x r, fun h => quantumCircle h y s; S01.diskLaw a R] +
      circCov x r y s| ≤ B := by
  have hxr : closedBall x r ⊆ points (S01.diskWindow a R) :=
    (closedBall_subset_closedBall (by linarith [hr.2])).trans (hx.trans hJU)
  have hys : closedBall y s ⊆ points (S01.diskWindow a R) :=
    (closedBall_subset_closedBall (by linarith [hs.2])).trans (hy.trans hJU)
  have hl := ((disk_circle_cov_limit a R hr.1 hs.1 hxr hys).sub
    (tendsto_logCov_circleTest hr.1 hs.1 hxr hys)).abs
  simp only [sub_neg_eq_add] at hl
  apply le_of_tendsto hl
  filter_upwards [N76_1CirclePatch.scales_limit.eventually (Iio_mem_nhds (half_pos hη))] with n hn
  have hxn : closedBall x (r + ((n : ℝ) + 1)⁻¹) ⊆ J :=
    (closedBall_subset_closedBall (by have hn' : ((n : ℝ) + 1)⁻¹ < η / 2 := hn; linarith [hr.2])).trans hx
  have hyn : closedBall y (s + ((n : ℝ) + 1)⁻¹) ⊆ J :=
    (closedBall_subset_closedBall (by have hn' : ((n : ℝ) + 1)⁻¹ < η / 2 := hn; linarith [hs.2])).trans hy
  exact disk_test_cov_error a R J B hB _ _ (circleTest_mass hr.1 (hxn.trans hJU)).1
    (circleTest_mass hs.1 (hyn.trans hJU)).1 (circleTest_mass hr.1 (hxn.trans hJU)).2
    (circleTest_mass hs.1 (hyn.trans hJU)).2
    ((circleTest_support hr.1 (hxn.trans hJU)).trans hxn)
    ((circleTest_support hs.1 (hyn.trans hJU)).trans hyn)

theorem U2_1_CircleBounds_of : CriticalFK.S01.U2_1_CircleBounds := by
  intro a R _
  refine ⟨disk_circlePatch a R, measurable_disk_quantumCircle a R, ?_⟩
  intro K hK hKU
  obtain ⟨η, hη, J, _, hJU, hballs, B, hB⟩ := compact_disk_buffer a R hK hKU
  refine ⟨η / 2, half_pos hη, |B| + Real.log 2 + 4, by positivity, ?_, ?_⟩
  · intro x hx
    exact (closedBall_subset_closedBall (by linarith : η / 2 ≤ η)).trans ((hballs x hx).trans hJU)
  · intro x hx y hy r hr s hs
    have hxr : closedBall x r ⊆ points (S01.diskWindow a R) :=
      (closedBall_subset_closedBall (by linarith [hr.2])).trans ((hballs x hx).trans hJU)
    have hys : closedBall y s ⊆ points (S01.diskWindow a R) :=
      (closedBall_subset_closedBall (by linarith [hs.2])).trans ((hballs y hy).trans hJU)
    constructor
    · have h1 := disk_circle_cov_error a R hη hJU hB hr hs (hballs x hx) (hballs y hy)
      have h2 := circle_cov_log_max hr.1 hs.1 x y
      rw [one_div, Real.log_inv, sub_neg_eq_add]
      have he : cov[fun h => quantumCircle h x r, fun h => quantumCircle h y s; S01.diskLaw a R] +
          Real.log (max ‖x - y‖ (max r s)) =
          (cov[fun h => quantumCircle h x r, fun h => quantumCircle h y s; S01.diskLaw a R] +
            circCov x r y s) - (circCov x r y s - Real.log (max ‖x - y‖ (max r s))) := by ring
      rw [he]
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans (by linarith [le_abs_self B]))
    · intro _ hlo hhi
      refine (disk_increment_bound a R hr.1 hs.1 hxr hys hlo hhi).trans ?_
      apply mul_le_mul_of_nonneg_right
      · have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        linarith [abs_nonneg B]
      · exact add_nonneg (div_nonneg (norm_nonneg _) (le_min hr.1.le hs.1.le)) (abs_nonneg _)

end CriticalFK.P40

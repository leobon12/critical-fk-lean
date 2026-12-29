import CriticalFK.P121Grid
import CriticalFK.S06DefsImages

/-! P132: two near points of the circle lie in one closed arc which lies in a small ball. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P132
open CriticalFK.S04 CriticalFK.S06 CriticalFK.P91 CriticalFK.P121

theorem dist_circleFrom {x : ℂ} (hx : x ∈ boundaryCircle) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1/2)) :
    dist (circleFrom x t) x = 2 * Real.sin (Real.pi * t) := by
  have h : ‖x‖ = 1 := hx
  have hp := Real.pi_pos
  have e : circleFrom x t - x = x * (Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) - 1) := by
    unfold circleFrom; rw [mul_comm Complex.I]; ring
  rw [dist_eq_norm, e, norm_mul, h, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * t / 2 = Real.pi * t by ring, Real.norm_of_nonneg]
  exact mul_nonneg two_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hp.le ht.1) (by nlinarith [ht.2]))

/-- The short arc from `x`. -/
theorem arc_short {x : ℂ} (hx : x ∈ boundaryCircle) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1/2)) :
    CircleArc (closure (initialArc x t)) ∧ x ∈ closure (initialArc x t) ∧ circleFrom x t ∈ closure (initialArc x t) ∧
      closure (initialArc x t) ⊆ Metric.closedBall x (dist (circleFrom x t) x) := by
  have hp := Real.pi_pos
  have e : initialArc x t = circleFrom x '' Ico 0 t := by
    have := arc_param hx 0 (t := t) (by linarith [ht.2])
    rwa [circleFrom_zero, zero_add] at this
  have e2 : closure (initialArc x t) ⊆ circleFrom x '' Icc 0 t := by
    have := closure_arc hx 0 (t := t) (by linarith [ht.2])
    rwa [circleFrom_zero, zero_add] at this
  refine ⟨⟨x, hx, t, ⟨ht.1.le, by linarith [ht.2]⟩, rfl⟩, ?_, ?_, fun z hz => ?_⟩
  · refine subset_closure ?_
    rw [e]; exact ⟨0, ⟨le_rfl, ht.1⟩, circleFrom_zero x⟩
  · rw [e]
    refine image_closure_subset_closure_image (continuous_circleFrom x) ⟨t, ?_, rfl⟩
    rw [closure_Ico ht.1.ne]; exact ⟨ht.1.le, le_rfl⟩
  · obtain ⟨u, hu, rfl⟩ := e2 hz
    rw [Metric.mem_closedBall, dist_circleFrom hx ⟨hu.1, hu.2.trans ht.2⟩, dist_circleFrom hx ⟨ht.1.le, ht.2⟩]
    refine mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_) two_pos.le
    · nlinarith [hu.1]
    · nlinarith [ht.2]
    · exact mul_le_mul_of_nonneg_left hu.2 hp.le

theorem exists_arc {u v : ℂ} (hu : u ∈ boundaryCircle) (hv : v ∈ boundaryCircle) (h : u ≠ v) :
    ∃ A w, CircleArc A ∧ u ∈ A ∧ v ∈ A ∧ w ∈ boundaryCircle ∧ A ⊆ Metric.closedBall w (dist u v) := by
  have ht := turn_mem u v
  have e := circleFrom_turn hu hv
  have h0 : 0 < turn u v := lt_of_le_of_ne ht.1 fun h0 => h (by rw [← e, ← h0, circleFrom_zero])
  rcases le_or_gt (turn u v) (1/2) with h1 | h1
  · obtain ⟨a, b, c, d⟩ := arc_short hu ⟨h0, h1⟩
    rw [e] at c d
    exact ⟨_, u, a, b, c, hu, by rwa [dist_comm u v]⟩
  · have e' : circleFrom v (1 - turn u v) = u := by
      conv_lhs => rw [← e]
      rw [turn_circleFrom hu ht, circleFrom_add, add_sub_cancel, circleFrom_one]
    obtain ⟨a, b, c, d⟩ := arc_short hv (t := 1 - turn u v) ⟨by linarith [ht.2], by linarith⟩
    rw [e'] at c d
    exact ⟨_, v, a, c, b, hv, d⟩

end CriticalFK.P132

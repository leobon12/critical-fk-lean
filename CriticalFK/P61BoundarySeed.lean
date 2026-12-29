import CriticalFK.P61BoundaryMarkov

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32

def seedTest : C(ℝ, ℝ) := ⟨fun x => max 0 (1 - 4 * ‖x‖), by fun_prop⟩

theorem seedTest_support : tsupport seedTest ⊆ Metric.closedBall 0 (1 / 4) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hp : 0 < 1 - 4 * ‖x‖ := by
    by_contra hn
    apply hx
    exact max_eq_left (le_of_not_gt hn)
  simp only [Metric.mem_closedBall, dist_zero_right]
  linarith

theorem seed_positive (hpos : F2_PositiveProbability) :
    0 < S01.diskLaw (0:ℝ) 1 {h | 0 < diskChaos 0 1 h (Metric.ball 0 (1 / 2))} := by
  have hK : Metric.closedBall (0 : ℝ) (1 / 4) ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  simp only [F2_PositiveProbability, edgeInterval_eq_ball] at hpos
  have hp := hpos 0 1 (by norm_num) (Metric.closedBall 0 (1 / 4))
    (isCompact_closedBall _ _) hK seedTest ⟨seedTest_support, fun _ => le_max_left _ _⟩
    ⟨0, by norm_num [seedTest]⟩
  refine hp.trans_le (measure_mono fun h hh => mass_pos_of_integral_pos ?_ hh)
  exact (subset_closure : Function.support seedTest ⊆ tsupport seedTest).trans (seedTest_support.trans
    (Metric.closedBall_subset_ball (by norm_num)))

theorem seed_failure_lt_one (hpos : F2_PositiveProbability) :
    S01.diskLaw (0:ℝ) 1 {h | diskChaos 0 1 h (Metric.ball 0 (1 / 2)) = 0} < 1 := by
  letI := diskLaw_probability 0 1
  have hm : MeasurableSet {h | diskChaos 0 1 h (Metric.ball 0 (1 / 2)) = 0} :=
    measurableSet_eq_fun (diskChaos_eval_measurable 0 1 Metric.isOpen_ball.measurableSet)
      measurable_const
  have he : {h | diskChaos 0 1 h (Metric.ball 0 (1 / 2)) = 0}ᶜ =
      {h | 0 < diskChaos 0 1 h (Metric.ball 0 (1 / 2))} := by
    ext h
    simp only [mem_compl_iff, mem_setOf_eq, pos_iff_ne_zero]
  have hp := seed_positive hpos
  rw [← he] at hp
  rw [measure_compl hm (measure_ne_top _ _), measure_univ] at hp
  exact (tsub_pos_iff_lt).mp hp

theorem seed_failure_scaling (hscale : F2_Scaling) (z : ℝ) (r : ℝ) (hr : 0 < r) :
    S01.diskLaw z r {h | diskChaos z r h (Metric.ball z (r / 2)) = 0} =
      S01.diskLaw (0:ℝ) 1 {h | diskChaos 0 1 h (Metric.ball 0 (1 / 2)) = 0} := by
  have hm := diskChaos_eval_measurable z r (A := Metric.ball z (r / 2))
    Metric.isOpen_ball.measurableSet
  have hm0 := diskChaos_eval_measurable 0 1 (A := Metric.ball 0 (1 / 2))
    Metric.isOpen_ball.measurableSet
  simp only [F2_Scaling, edgeInterval_eq_ball] at hscale
  have he := congrArg (fun μ : Measure ℝ≥0∞ => μ {0}) (hscale z r hr)
  have hmul : Measurable (fun h => ENNReal.ofReal (r ^ 2) *
      diskChaos 0 1 h (Metric.ball 0 (1 / 2))) := measurable_const.mul hm0
  rw [Measure.map_apply hm (measurableSet_singleton 0),
    Measure.map_apply hmul (measurableSet_singleton 0)] at he
  have hp : ENNReal.ofReal (r ^ 2) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  change S01.diskLaw z r {h | diskChaos z r h (Metric.ball z (r / 2)) = 0} =
    S01.diskLaw (0:ℝ) 1 {h | ENNReal.ofReal (r ^ 2) *
      diskChaos 0 1 h (Metric.ball 0 (1 / 2)) = 0} at he
  simpa only [mul_eq_zero, hp, false_or] using he

end CriticalFK.P61.Boundary

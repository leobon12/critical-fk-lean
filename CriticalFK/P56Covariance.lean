import CriticalFK.P56Kernel
import CriticalFK.P56Regularity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint LQGMetric
open IGBlueprint.Lib MoT.S03A1A LQGMetric.CircleAvg

namespace CriticalFK.P56
open S31

theorem circle_cov_same {x : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    circCov x r x s = Real.log (max s r) := by
  refine Real.circleAverage_const_on_circle fun w hw => ?_
  rw [abs_of_pos hr, mem_sphere_iff_norm] at hw
  rw [circLog_eq_log_max hs, norm_sub_rev, hw]

theorem circle_cov_far {x y : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : r + s ≤ ‖x-y‖) : circCov x r y s = Real.log ‖x-y‖ := by
  have he : circCov x r y s = circLog x r y := by
    unfold circCov circLog
    apply Real.circleAverage_congr_sphere
    intro w hw
    rw [abs_of_pos hr, mem_sphere_iff_norm] at hw
    have hw' : s ≤ ‖y-w‖ := by
      have := norm_sub_norm_le (x-y) (x-w)
      rw [show x-y-(x-w) = w-y by ring, norm_sub_rev w y, norm_sub_rev x w, hw] at this
      linarith
    change circLog y s w = Real.log ‖w-y‖
    rw [circLog_eq_log_max hs, max_eq_right hw', norm_sub_rev]
  rw [he, circLog_eq_log_max hr, max_eq_right (by linarith)]

theorem diskRegular_eq {z x y : ℂ} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ ball z r) (hy : y ∈ ball z r) :
    diskRegular z r x y = -zbg z r x y := by
  have hn := ball_ne (mem_ball_iff_norm.mp hx) (mem_ball_iff_norm.mp hy)
  rw [diskRegular, Real.log_div (norm_ne_zero_iff.mpr hn) hr.ne']
  unfold zbg
  ring

theorem A1_ExactCovariance_of : CriticalFK.S31.A1_ExactCovariance := by
  intro z r K t₀ hA
  let X (p : K × Ici t₀) (h : Fld (S01.diskWindow z r)) := circle h p.1 p.2
  have hg := N76_1ProcessLaw.actual_process_limit (P40.disk_admissible z r)
    (fun n (p : K × Ici t₀) => circleTest (U := S01.diskWindow z r) p.1 (Real.exp (-p.2)) n)
    X (fun p => measurable_circle_eval _ _) (fun p =>
      (P40.disk_rawGood z r).mono fun h hh => hh _ _ (circle_interior hA p.1.2 p.2.2))
  refine ⟨hg.1, ?_, ?_, ?_⟩
  · intro x hx s hs
    exact ⟨hg.2.1 (⟨x,hx⟩,⟨s,hs⟩), (hg.1.hasGaussianLaw_eval (⟨x,hx⟩,⟨s,hs⟩)).memLp_two⟩
  · intro x hx s hs t ht
    change cov[fun h => quantumCircle h x (Real.exp (-s)),
      fun h => quantumCircle h x (Real.exp (-t)); S01.diskLaw z r] = _
    rw [disk_circle_cov_exact z r (Real.exp_pos _) (Real.exp_pos _)
      (circle_interior hA hx hs).2 (circle_interior hA hx ht).2,
      circle_cov_same (Real.exp_pos _) (Real.exp_pos _),
      diskRegular_eq hA.1 (hA.2.2.1 hx) (hA.2.2.1 hx)]
    rcases le_total s t with hst | hts
    · rw [max_eq_right (Real.exp_le_exp.mpr (neg_le_neg hst)), Real.log_exp, min_eq_left hst]
      ring
    · rw [max_eq_left (Real.exp_le_exp.mpr (neg_le_neg hts)), Real.log_exp, min_eq_right hts]
      ring
  · intro x hx y hy s hs t ht hfar
    change cov[fun h => quantumCircle h x (Real.exp (-s)),
      fun h => quantumCircle h y (Real.exp (-t)); S01.diskLaw z r] = _
    rw [disk_circle_cov_exact z r (Real.exp_pos _) (Real.exp_pos _)
      (circle_interior hA hx hs).2 (circle_interior hA hy ht).2,
      circle_cov_far (Real.exp_pos _) (Real.exp_pos _) hfar,
      diskGreen, diskRegular_eq hA.1 (hA.2.2.1 hx) (hA.2.2.1 hy)]
    ring

end CriticalFK.P56

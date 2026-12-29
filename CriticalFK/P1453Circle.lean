import CriticalFK.P568Defs
import MoT.S03A2E

/-! P1453: a circle reading does not see a continuous function which lives strictly inside the circle. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1453
open IGBlueprint.Lib IGBlueprint.Lib.N76_1CircleRead

theorem kernel_inside {ε : ℝ} (hε : 0 < ε) {z w : ℂ} {r : ℝ} (hr : 0 < r) (h : dist w z + ε < r) :
    circleKernel ε (z, r) w = 0 := by
  unfold circleKernel Real.circleAverage
  have e : ∀ θ : ℝ, scaledBump ε (w - circleMap z r θ) = 0 := fun θ => by
    refine scaledBump_zero hε ?_
    have h1 : dist (circleMap z r θ) z = r := by
      have := circleMap_mem_sphere z hr.le θ
      exact this
    have h2 := dist_triangle_left (circleMap z r θ) z w
    rw [← dist_eq_norm]
    linarith
  simp [e]

theorem qc_change {f : ℂ → ℝ} (hf : Continuous f) (h : PlaneField) {z : ℂ} {r s : ℝ} (hr : 0 < r) (hs : s < r)
    (hz : ∀ w, f w ≠ 0 → dist w z ≤ s) :
    quantumCircle (h + regular ⊤ f) z r = quantumCircle h z r := by
  have hU : Metric.closedBall z (2 * r) ⊆ points (⊤ : Window) := subset_univ _
  refine MoT.S03A2.scalarLimit_congr ((MoT.S03A2.term_eq hr hU).trans (EventuallyEq.trans ?_ (MoT.S03A2.term_eq hr hU).symm))
  filter_upwards [IGBlueprint.Lib.N76_1CirclePatch.scales_limit.eventually (gt_mem_nhds (sub_pos.2 hs))] with n hn
  have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have h0 : regular (⊤ : Window) f (circleTest (U := ⊤) z r n) = 0 := by
    rw [N25_2.regular_apply (hf.locallyIntegrable.locallyIntegrableOn _)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun w => ?_)
    by_cases hw : f w = 0
    · simp [hw]
    · change f w * circleTest (U := ⊤) z r n w = 0
      rw [N76_1Fin.circleTest_apply hr (subset_univ _), kernel_inside ht hr (by linarith [hz w hw]), mul_zero]
  change h (circleTest (U := ⊤) z r n) + regular ⊤ f (circleTest (U := ⊤) z r n) = _
  rw [h0, add_zero]

end CriticalFK.P1453

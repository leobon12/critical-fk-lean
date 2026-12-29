import CriticalFK.F03RealInverse
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Real MeasureTheory Filter Set Metric
open scoped Topology

namespace CriticalFK.F03

/-- Quantitative local inversion in a disk, with uniqueness on the closed disk. -/
lemma inverse_in_disk {f : ℂ → ℂ} {a y z : ℂ} {r : ℝ}
    (ha : a ≠ 0) (hr : 0 < r)
    (hf : ∀ w ∈ closedBall z r, DifferentiableAt ℂ f w)
    (hd : ∀ w ∈ closedBall z r, ‖1 - deriv f w / a‖ ≤ 1 / 4)
    (he : ‖(f z - y) / a‖ ≤ r / 2) :
    ∃ w ∈ ball z r, f w = y ∧ ∀ v ∈ closedBall z r, f v = y → v = w := by
  let g := fun w => w - (f w - y) / a
  have hgd (w : ℂ) (hw : w ∈ closedBall z r) :
      HasDerivAt g (1 - deriv f w / a) w := by
    exact (hasDerivAt_id w).fun_sub (((hf w hw).hasDerivAt.sub_const y).div_const a)
  have hgl : LipschitzOnWith (1 / 4 : NNReal) g (closedBall z r) := by
    apply (convex_closedBall z r).lipschitzOnWith_of_nnnorm_deriv_le
      (fun w hw => (hgd w hw).differentiableAt)
    intro w hw
    rw [(hgd w hw).deriv]
    exact_mod_cast hd w hw
  have hgz : dist (g z) z ≤ r / 2 := by
    simpa only [g, dist_eq_norm, sub_sub_cancel_left, norm_neg] using he
  have hmap : MapsTo g (closedBall z r) (closedBall z r) := by
    intro w hw
    have h := hgl.dist_le_mul w hw z (mem_closedBall_self hr.le)
    have htri := dist_triangle (g w) (g z) z
    have hw' : dist w z ≤ r := hw
    change dist (g w) z ≤ r
    norm_num at h
    linarith
  have hcontract : ContractingWith (1 / 4 : NNReal) (hmap.restrict g _ _) := by
    refine ⟨by norm_num, ?_⟩
    exact hgl.to_restrict
  obtain ⟨w, hw, hfix, _, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hmap hcontract (x := z) (mem_closedBall_self hr.le)
    (by simp)
  have hfw : f w = y := by
    have heq : w - (f w - y) / a = w := hfix
    have hzero : (f w - y) / a = 0 := by linear_combination -heq
    exact sub_eq_zero.mp ((div_eq_zero_iff).mp hzero |>.resolve_right ha)
  have hbw : w ∈ ball z r := by
    have h := hgl.dist_le_mul w hw z (mem_closedBall_self hr.le)
    have htri := dist_triangle (g w) (g z) z
    have hw' : dist w z ≤ r := hw
    rw [hfix] at h htri
    change dist w z < r
    norm_num at h
    linarith
  refine ⟨w, hbw, hfw, ?_⟩
  intro v hv hfv
  have hvg : g v = v := by simp [g, hfv]
  have h := hgl.dist_le_mul v hv w hw
  rw [hvg, hfix] at h
  norm_num at h
  exact dist_eq_zero.mp (by linarith [dist_nonneg (x := v) (y := w)])

end CriticalFK.F03

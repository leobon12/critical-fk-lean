import CriticalFK.P525Deterministic
import CriticalFK.P03PositiveWinding
import CriticalFK.P526Curves
import Mathlib.Analysis.Complex.AbsMax

/-! P1437: a loop of winding one in a planar chart contains a simple loop, not longer, whose
Jordan inside contains the centre and stays in the same disk. -/
noncomputable section
open Set Filter Topology unitInterval
open scoped ENNReal Classical
open LQGMetric.MetricGeometry QuantumZipper.CA.Topo
namespace CriticalFK.P1437

theorem range_circleLoop : range (circleLoop 1) = Metric.sphere (0 : ℂ) 1 := by
  have h := image_circleMap_Ioc (0 : ℂ) 1
  rw [abs_one] at h
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    simpa using P03.norm_circleLoop_one t
  · rw [← h]
    rintro _ ⟨s, hs, rfl⟩
    have hp : (0 : ℝ) < 2 * Real.pi := by positivity
    refine ⟨⟨s / (2 * Real.pi), div_nonneg hs.1.le hp.le, (div_le_one hp).mpr hs.2⟩, ?_⟩
    change circleMap 0 1 (2 * Real.pi * (s / (2 * Real.pi))) = _
    rw [mul_div_cancel₀ _ hp.ne']

/-- A point about which the loop winds lies inside. -/
theorem center_inside (G : ℂ ≃ₜ ℂ) (z : ℂ) (c : C(I, ℂ))
    (he : ∀ t, c t = G (circleLoop 1 t) - z) (hc0 : ∀ t, c t ≠ 0)
    (hdeg : loopDeg c hc0 ≠ 0) : ‖G.symm z‖ < 1 := by
  by_contra hn
  have hGa : G (G.symm z) = z := G.apply_symm_apply z
  have hnorm : ‖G.symm z‖ ≠ 1 := by
    intro ha
    have hm : G.symm z ∈ range (circleLoop 1) := by rw [range_circleLoop]; simpa using ha
    obtain ⟨t, ht⟩ := hm
    exact hc0 t (by rw [he, ht, hGa, sub_self])
  have hout : 1 < ‖G.symm z‖ := lt_of_le_of_ne (le_of_not_gt hn) hnorm.symm
  let H : C(I × I, ℂ) := ⟨fun p =>
    G (((1 - (p.2 : ℝ) : ℝ) : ℂ) * circleLoop 1 p.1) - z, by fun_prop⟩
  have hH : ∀ p, H p ≠ 0 := by
    intro p hp
    have heq : ((1 - (p.2 : ℝ) : ℝ) : ℂ) * circleLoop 1 p.1 = G.symm z :=
      G.injective ((sub_eq_zero.mp hp).trans hGa.symm)
    have hnle : ‖((1 - (p.2 : ℝ) : ℝ) : ℂ) * circleLoop 1 p.1‖ ≤ 1 := by
      rw [norm_mul, P03.norm_circleLoop_one, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.2.2.2)]
      linarith [p.2.2.1]
    rw [heq] at hnle
    exact not_le_of_gt hout hnle
  have hclosed : ∀ s, H (0, s) = H (1, s) := by
    intro s
    change G (_ * circleLoop 1 0) - z = G (_ * circleLoop 1 1) - z
    rw [P03.circleLoop_one_closed]
  have h0 : slice H 0 = c := by ext t; simp [slice, H, he]
  have h1 : slice H 1 = ContinuousMap.const I (G 0 - z) := by ext t; simp [slice, H]
  have hn0 : G 0 - z ≠ 0 := by simpa [H] using hH (0, 1)
  have hd := loopDeg_homotopy H hH hclosed
  have hd0 := P03.loopDeg_congr_map (fun t => hH (t, 0)) hc0 h0
  have hd1 := P03.loopDeg_congr_map (fun t => hH (t, 1)) (fun _ => hn0) h1
  exact hdeg (hd0.symm.trans (hd.trans (hd1.trans (loopDeg_const _ hn0))))

/-- The Jordan inside of a simple loop which winds about `p` inside a disk about `p`. -/
theorem jordan_inside (q : C(I, ℂ)) (hc : q 0 = q 1) (hi : InjOn q (Iio (1 : I))) (p : ℂ)
    (c : C(I, ℂ)) (he : ∀ t, c t = q t - p) (hc0 : ∀ t, c t ≠ 0) (hdeg : loopDeg c hc0 ≠ 0)
    {r : ℝ} (hr : ∀ t, ‖q t - p‖ ≤ r) :
    ∃ O : Set ℂ, IsOpen O ∧ IsConnected O ∧ p ∈ O ∧ frontier O = range q ∧
      closure O ⊆ Metric.closedBall p r ∧ IsCompact (closure O) := by
  obtain ⟨G, hG⟩ := P03.simple_loop_schoenflies q hc hi
  have hin := center_inside G p c (fun t => by rw [he, hG]) hc0 hdeg
  have hcl : closure (G '' Metric.ball (0 : ℂ) 1) = G '' Metric.closedBall 0 1 := by
    rw [← G.image_closure, closure_ball _ one_ne_zero]
  have hfr : frontier (G '' Metric.ball (0 : ℂ) 1) = range q := by
    rw [← G.image_frontier, frontier_ball _ one_ne_zero, ← range_circleLoop, ← range_comp]
    exact congrArg range (funext hG)
  have hcomp : IsCompact (closure (G '' Metric.ball (0 : ℂ) 1)) := by
    rw [hcl]; exact (isCompact_closedBall _ _).image G.continuous
  refine ⟨G '' Metric.ball 0 1, G.isOpenMap _ Metric.isOpen_ball,
    (Metric.isConnected_ball one_pos).image _ G.continuous.continuousOn,
    ⟨G.symm p, by simpa using hin, G.apply_symm_apply p⟩, hfr, fun z hz => ?_, hcomp⟩
  rw [mem_closedBall_iff_norm]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z : ℂ => z - p)
    (hcomp.isBounded.subset subset_closure)
    (Differentiable.diffContOnCl (by fun_prop)) (fun w hw => ?_) hz
  rw [hfr] at hw
  obtain ⟨t, rfl⟩ := hw
  exact hr t

theorem essential_of_winding {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) (c : C(I, X))
    (hc : c 0 = c 1) (h0 : ∀ t, f (c t) ≠ 0) (θ : C(I, ℝ)) (hθ : θ 1 - θ 0 = 2 * Real.pi)
    (he : ∀ t, f (c t) = (‖f (c t)‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) :
    P03.EssentialLoop (range c) f c := by
  have hn : ∀ t, ‖f (c t)‖ ≠ 0 := fun t => norm_ne_zero_iff.mpr (h0 t)
  have hlog : Continuous fun t : I => Real.log ‖f (c t)‖ :=
    (f.continuous.comp c.continuous).norm.log hn
  let L : C(I, ℂ) := ⟨fun t => (Real.log ‖f (c t)‖ : ℂ) + (θ t : ℂ) * Complex.I,
    (Complex.continuous_ofReal.comp hlog).add
      ((Complex.continuous_ofReal.comp θ.continuous).mul continuous_const)⟩
  refine P03.essentialLoop_of_log_jump f c Subset.rfl hc L (fun t => ?_) (fun h => ?_)
  · change Complex.exp ((Real.log ‖f (c t)‖ : ℂ) + (θ t : ℂ) * Complex.I) = _
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr (h0 t)), ← he]
  · have him := congrArg Complex.im h
    have h2 : θ 1 = θ 0 := by simpa [L] using him
    have := Real.pi_pos
    linarith

end CriticalFK.P1437

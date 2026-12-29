import CriticalFK.S06StatementsProxy
import CriticalFK.S06StatementsImages
import IGBlueprint.Lib.N76_1ScalarReadings
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.AbsMax

/-! P121: Cauchy's estimate on the strip (`U4_6_weight`) and the diameter bound by the maximum
principle (`U4_7_domain`). -/

noncomputable section
open MeasureTheory Set Filter Topology LQGMetric IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P121
open CriticalFK.S06

theorem gamma0_pos : 0 < gamma0 := gamma0_spec.1

theorem Q_gamma0 : LQGMetric.Q gamma0 = Q0 := rfl

theorem chargeWeight_nonneg {γ : ℝ} (hγ : γ ∈ Ioc gamma0 (2 : ℝ)) : 0 ≤ chargeWeight γ := by
  have h0 := gamma0_pos
  have hg : 0 < γ := h0.trans hγ.1
  refine mul_nonneg gamma0_spec.2.2.1.le ?_
  rw [← Q_gamma0, sub_nonneg, LQGMetric.Q, LQGMetric.Q, ← sub_nonneg]
  have : 2 / gamma0 + gamma0 / 2 - (2 / γ + γ / 2) =
      (γ - gamma0) * (4 - gamma0 * γ) / (2 * gamma0 * γ) := by field_simp; ring
  rw [this]
  have h1 : gamma0 * γ ≤ 4 := by nlinarith [hγ.1, hγ.2]
  exact div_nonneg (mul_nonneg (by linarith [hγ.1]) (by linarith)) (by positivity)

theorem chargeWeight_le {γ : ℝ} (hγ : γ ∈ Ioc gamma0 (2 : ℝ)) :
    chargeWeight γ ≤ xi0 * (Q0 - 2) := by
  have hg : 0 < γ := gamma0_pos.trans hγ.1
  refine mul_le_mul_of_nonneg_left ?_ gamma0_spec.2.2.1.le
  have : LQGMetric.Q γ - 2 = (2 - γ) ^ 2 / (2 * γ) := by unfold LQGMetric.Q; field_simp; ring
  have h2 : 0 ≤ (2 - γ) ^ 2 / (2 * γ) := by positivity
  linarith

theorem stripRadius_pos {z : ℂ} (hz : z ∈ points quantumStrip) : 0 < stripRadius z := by
  rw [_root_.IGBlueprint.Lib.N76_1Readings.points_strip] at hz
  exact lt_min one_pos (lt_min hz.1 (sub_pos.2 hz.2))

theorem ball_strip (z : ℂ) : Metric.ball z (stripRadius z) ⊆ points quantumStrip := by
  intro w hw
  rw [_root_.IGBlueprint.Lib.N76_1Readings.points_strip]
  have h1 : |w.im - z.im| < stripRadius z := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans_lt (by rwa [← dist_eq_norm])
  have h2 : stripRadius z ≤ z.im := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : stripRadius z ≤ Real.pi - z.im := (min_le_right _ _).trans (min_le_right _ _)
  rw [abs_lt] at h1
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

theorem deriv_strip {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (points quantumStrip))
    (hm : MapsTo F (points quantumStrip) (Metric.ball 0 1)) {z : ℂ}
    (hz : z ∈ points quantumStrip) : ‖deriv F z‖ ≤ 2 / stripRadius z := by
  have hr := stripRadius_pos hz
  have hs : Metric.closedBall z (stripRadius z / 2) ⊆ points quantumStrip :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans (ball_strip z)
  have hd : DiffContOnCl ℂ F (Metric.ball z (stripRadius z / 2)) := by
    refine DifferentiableOn.diffContOnCl ?_
    exact hF.mono (Metric.closure_ball_subset_closedBall.trans hs)
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr) hd (C := 1)
    (fun w hw => (mem_ball_zero_iff.1 (hm (hs (Metric.sphere_subset_closedBall hw)))).le)
  calc _ ≤ _ := h
    _ = _ := by field_simp

theorem U4_6_weight_of : CriticalFK.S06.U4_6_weight := by
  intro γ hγ F hF hm
  refine ⟨fun z hz => deriv_strip hF hm hz, fun z hz => ?_⟩
  have hr := stripRadius_pos hz
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖deriv F z‖ ^ chargeWeight γ ≤ (2 / stripRadius z) ^ chargeWeight γ :=
        Real.rpow_le_rpow (norm_nonneg _) (deriv_strip hF hm hz) (chargeWeight_nonneg hγ)
    _ = 2 ^ chargeWeight γ * stripRadius z ^ (-chargeWeight γ) := by
        rw [Real.div_rpow two_pos.le hr.le, Real.rpow_neg hr.le, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le one_le_two (chargeWeight_le hγ))
        (Real.rpow_nonneg hr.le _)

theorem U4_7_domain_of : CriticalFK.S06.U4_7_domain := by
  intro F hd hc
  have hdc : DiffContOnCl ℂ F (Metric.ball 0 1) :=
    ⟨hd, by rwa [closure_ball (0 : ℂ) one_ne_zero]⟩
  have hb : Bornology.IsBounded (F '' Metric.sphere 0 1) :=
    (((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
      (hc.mono Metric.sphere_subset_closedBall))).isBounded
  have hfr : frontier (Metric.ball (0 : ℂ) 1) = Metric.sphere 0 1 := frontier_ball _ one_ne_zero
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := closure_ball _ one_ne_zero
  set C := Metric.diam (F '' Metric.sphere 0 1)
  have h0 : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ∀ w ∈ Metric.sphere (0 : ℂ) 1, ‖F z - F w‖ ≤ C := by
    intro z hz w hw
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hb (mem_image_of_mem F hz) (mem_image_of_mem F hw)
  have h1 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ w ∈ Metric.sphere (0 : ℂ) 1,
      ‖F z - F w‖ ≤ C := by
    intro z hz w hw
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      (hdc.sub_const (F w)) (fun v hv => h0 v (hfr ▸ hv) w hw) (hcl ▸ hz)
  have h2 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      ‖F z - F w‖ ≤ C := by
    intro z hz w hw
    rw [norm_sub_rev]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      (hdc.sub_const (F z)) (fun v hv => ?_) (hcl ▸ hw)
    rw [norm_sub_rev]
    exact h1 z hz v (hfr ▸ hv)
  refine Metric.ediam_le ?_
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  rw [edist_dist, dist_eq_norm]
  refine (ENNReal.ofReal_le_ofReal (h2 z hz w hw)).trans ?_
  exact ENNReal.ofReal_toReal_le

end CriticalFK.P121

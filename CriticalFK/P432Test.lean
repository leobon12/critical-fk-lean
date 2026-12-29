import MoT.S03A2MB
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! P432: the test estimate of the length is stable under a logarithmic addition at 0. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Real Pointwise

namespace CriticalFK.P432
open MoT.S03A3 MoT.S03A2 MoT.Sk03 MoT.S03A2M

/-- The size of the singular addition. -/
def sg (x : ℂ) : ℝ := ‖x‖ ^ (-(1 / 2) : ℝ)

theorem sg_nonneg (x : ℂ) : 0 ≤ sg x := Real.rpow_nonneg (norm_nonneg _) _
theorem sg_meas : Measurable sg := measurable_norm.pow_const _

theorem sg_ball : IntegrableOn sg (Metric.ball 0 1) := by
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1 / 2) (by rw [Complex.finrank_real_complex]; norm_num) (by norm_num) ?_ ?_
  · exact Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sg_nonneg x), one_mul, sg]
  · exact sg_meas.aestronglyMeasurable

theorem sg_scale {r : ℝ} (hr : 0 < r) : IntegrableOn sg (Metric.ball 0 r) ∧
    ∫ x in Metric.ball (0 : ℂ) r, sg x = r ^ (3 / 2 : ℝ) * ∫ x in Metric.ball (0 : ℂ) 1, sg x := by
  have e : ∀ x : ℂ, sg (r • x) = r ^ (-(1 / 2) : ℝ) * sg x := fun x => by
    unfold sg; rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _)]
  have hb : r • Metric.ball (0 : ℂ) 1 = Metric.ball 0 r := by
    rw [smul_unitBall hr.ne', Real.norm_of_nonneg hr.le]
  have h1 := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℂ) sg (Metric.ball 0 1) hr
  rw [hb, Complex.finrank_real_complex] at h1
  simp only [e] at h1
  rw [integral_const_mul, smul_eq_mul] at h1
  constructor
  · refine (integrable_indicator_iff Metric.isOpen_ball.measurableSet).1 ((integrable_comp_smul_iff (volume : Measure ℂ) _ hr.ne').1 ?_)
    have h2 : Integrable ((Metric.ball (0 : ℂ) 1).indicator fun x => r ^ (-(1 / 2) : ℝ) * sg x) :=
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 (sg_ball.const_mul _)
    refine h2.congr (Eventually.of_forall fun x => ?_)
    have m : x ∈ Metric.ball (0 : ℂ) 1 ↔ r • x ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
      constructor <;> intro h <;> nlinarith
    show (Metric.ball (0 : ℂ) 1).indicator _ x = (Metric.ball (0 : ℂ) r).indicator sg (r • x)
    by_cases hx : x ∈ Metric.ball (0 : ℂ) 1
    · rw [indicator_of_mem hx, indicator_of_mem (m.1 hx), e]
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx (m.2 h)]
  · have h3 : r ^ (3 / 2 : ℝ) = r ^ 2 * r ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr]; norm_num
    rw [h3, mul_assoc, h1, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem sg_int : ∃ c : ℝ, 0 ≤ c ∧ ∀ (a : ℂ) (r : ℝ), 0 < r → IntegrableOn sg (Metric.closedBall a r) ∧
    ∫ x in Metric.closedBall a r, sg x ≤ c * r ^ (3 / 2 : ℝ) := by
  set c₀ := ∫ x in Metric.ball (0 : ℂ) 1, sg x
  have h0 : 0 ≤ c₀ := integral_nonneg fun x => sg_nonneg x
  refine ⟨π + c₀, by positivity, fun a r hr => ?_⟩
  obtain ⟨i1, i2⟩ := sg_scale hr
  set k : ℂ → ℝ := fun x => r ^ (-(1 / 2) : ℝ) + (Metric.ball (0 : ℂ) r).indicator sg x
  have hv : volume (Metric.closedBall a r) = ENNReal.ofReal (π * r ^ 2) := by
    rw [Complex.volume_closedBall, mul_comm π, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr.le]
    congr 1
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg Real.pi_pos.le]; rfl
  have fv : volume (Metric.closedBall a r) ≠ ⊤ := by rw [hv]; exact ENNReal.ofReal_ne_top
  have hi : Integrable ((Metric.ball (0 : ℂ) r).indicator sg) := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 i1
  have ik : IntegrableOn k (Metric.closedBall a r) := (integrableOn_const fv).add hi.integrableOn
  have le : ∀ x, sg x ≤ k x := fun x => by
    by_cases hx : x ∈ Metric.ball (0 : ℂ) r
    · simp only [k, indicator_of_mem hx]; exact le_add_of_nonneg_left (Real.rpow_nonneg hr.le _)
    · simp only [k, indicator_of_notMem hx, add_zero]
      rw [mem_ball_zero_iff, not_lt] at hx
      exact Real.rpow_le_rpow_of_nonpos hr hx (by norm_num)
  have is : IntegrableOn sg (Metric.closedBall a r) :=
    ik.mono' sg_meas.aestronglyMeasurable (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sg_nonneg x)]; exact le x)
  refine ⟨is, (integral_mono is ik le).trans ?_⟩
  have j1 : Integrable (fun _ : ℂ => r ^ (-(1 / 2) : ℝ)) (volume.restrict (Metric.closedBall a r)) := integrableOn_const fv
  show ∫ x in Metric.closedBall a r, (r ^ (-(1 / 2) : ℝ) + (Metric.ball (0 : ℂ) r).indicator sg x) ≤ _
  rw [integral_add j1 hi.integrableOn, setIntegral_const, Measure.real, hv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have e1 : π * r ^ 2 * r ^ (-(1 / 2) : ℝ) = π * r ^ (3 / 2 : ℝ) := by
    rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr]; norm_num
  have e2 : ∫ x in Metric.closedBall a r, (Metric.ball (0 : ℂ) r).indicator sg x ≤ r ^ (3 / 2 : ℝ) * c₀ := by
    rw [← i2, ← integral_indicator Metric.isOpen_ball.measurableSet]
    exact setIntegral_le_integral hi (Eventually.of_forall fun x => indicator_nonneg (fun _ _ => sg_nonneg _) x)
  rw [e1]; linarith

theorem unif_sing {W V : Window} {h : Fld V} (H : UnifTest W h) {C : ℝ} (hC : 0 ≤ C) {u : ℂ → ℝ}
    (hu : ContinuousOn u (points V)) (hb : ∀ w ∈ points V, |u w| ≤ C * sg w) : UnifTest W (h + regular V u) := by
  obtain ⟨D, hD, h1⟩ := H
  obtain ⟨c, hc, h2⟩ := sg_int
  refine ⟨D + C * c, by positivity, fun ψ a r A hr hB hψ => ?_⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (hψ.bdd a)
  obtain ⟨i1, i2⟩ := h2 a r hr
  have e1 : (h + regular V u) ψ = h ψ + ∫ x, u x * ψ x := by rw [← S03A2.reg_apply hu]; rfl
  have e2 : ∫ x, u x * ψ x = ∫ x in Metric.closedBall a r, u x * ψ x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [hψ.supp x (by simpa [dist_eq_norm] using hx), mul_zero]
  have e3 : |∫ x, u x * ψ x| ≤ C * c * A * r ^ (3 / 2 : ℝ) := by
    rw [e2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (i1.const_mul (C * A)) (Eventually.of_forall fun x => ?_)).trans ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hx : x ∈ points V
      · calc |u x| * |ψ x| ≤ C * sg x * A := mul_le_mul (hb x hx) (hψ.bdd x) (abs_nonneg _) (mul_nonneg hC (sg_nonneg _))
          _ = C * A * sg x := by ring
      · rw [image_eq_zero_of_notMem_tsupport fun h => hx (ψ.tsupport_subset h), abs_zero, mul_zero]
        exact mul_nonneg (mul_nonneg hC hA) (sg_nonneg _)
    · rw [integral_const_mul]
      calc _ ≤ C * A * (c * r ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left i2 (mul_nonneg hC hA)
        _ = _ := by ring
  rw [e1]
  have h3 := h1 ψ a r A hr hB hψ
  calc _ ≤ |h ψ| + |∫ x, u x * ψ x| := abs_add_le _ _
    _ ≤ D * A * r ^ (3 / 2 : ℝ) + C * c * A * r ^ (3 / 2 : ℝ) := add_le_add h3 e3
    _ = _ := by ring

/-- **The test estimate across 0.** -/
theorem test_cross {h h₀ : HField} {y : ℝ} (hy : y ≠ 0) (T₀ : EdgeTest {y}ᶜ h₀) (T : EdgeTest {0}ᶜ h) {u : ℂ → ℝ} (e : h = h₀ + regular hWin u)
    (hu : ContinuousOn u (points hWin)) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z ∈ points hWin, ‖z‖ < 1 → |u z| ≤ C * sg z) : EdgeTest univ h := by
  intro x _
  by_cases hx : x = 0
  · subst hx
    obtain ⟨r, hr, hrU, H1⟩ := T₀ 0 fun h => hy (mem_singleton_iff.1 h).symm
    set s := min r 1
    have hs : 0 < s := lt_min hr one_pos
    have h1 : Metric.ball ((0 : ℝ) : ℂ) s ⊆ Metric.ball ((0 : ℝ) : ℂ) r := Metric.ball_subset_ball (min_le_left _ _)
    have h2 : halfBallW 0 s ≤ hWin := (half_mono h1).trans hrU
    refine ⟨s, hs, h2, ?_⟩
    rw [e, S03S2.rest_add h2, rest_reg h2 hu]
    have H2 := unif_rest (half_mono h1) (ball_mono h1) H1
    rw [S03S2.rest_rest (half_mono h1) hrU] at H2
    refine unif_sing H2 hC (hu.mono h2) fun w hw => hb w (h2 hw) ?_
    have h3 := mem_ball_iff_norm.1 (show w ∈ Metric.ball ((0 : ℝ) : ℂ) s from hw.1)
    rw [Complex.ofReal_zero, sub_zero] at h3
    exact h3.trans_le (min_le_right _ _)
  · exact T x hx

end CriticalFK.P432

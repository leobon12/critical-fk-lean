import CriticalFK.P45Basic
import MoT.S04B1E
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P45
open S31

lemma ae_rho_div (δ R : ℝ) : ∀ᵐ w ∂brownLaw,
    Tendsto (fun T : ℝ => T⁻¹ * brownRho δ 0 R w T) atTop (𝓝 δ) := by
  have h := MoT.S04B1.ae_tendsto_div
  rw [MoT.S04L1.wiener_eq'] at h
  filter_upwards [h] with w hw
  have hW : Tendsto (fun T : ℝ => T⁻¹ * w T.toNNReal) atTop (𝓝 0) := by
    simpa [MoT.S04B1.driftPath] using hw 1 0 0
  have hh := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const R).add
    (tendsto_const_nhds (x := δ)) |>.sub hW
  simp only [zero_mul, zero_add, sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [brownRho, sub_zero]
  field_simp

/-- Positive drift makes the killed exponential vanish. No earlier statement is needed. -/
theorem B5_ExponentialRemainder_of : S31.B5_ExponentialRemainder := by
  intro δ hδ R _
  let F : ℝ → MoT.HalfPath → ℝ := fun T =>
    (brownAlive δ 0 T R).indicator (fun w => Real.exp (-2 * δ * brownRho δ 0 R w T))
  have hm (T : ℝ) : AEStronglyMeasurable (F T) brownLaw :=
    (((measurable_rho δ 0 R T).const_mul _).exp.indicator
      (measurableSet_alive δ 0 T R)).aestronglyMeasurable
  have hb : ∀ᶠ T : ℝ in atTop, ∀ᵐ w ∂brownLaw, ‖F T w‖ ≤ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact ae_of_all _ fun w => by
      by_cases hw : w ∈ brownAlive δ 0 T R
      · simp only [F, indicator_of_mem hw, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_one_iff.mpr
        have := hw T ⟨hT, le_rfl⟩
        nlinarith
      · simp [F, indicator_of_notMem hw]
  have hl : ∀ᵐ w ∂brownLaw, Tendsto (fun T => F T w) atTop (𝓝 0) := by
    filter_upwards [ae_rho_div δ R] with w hw
    have hg : Tendsto (fun T => brownRho δ 0 R w T) atTop atTop := by
      have hlin : ∀ᶠ T : ℝ in atTop, δ / 2 * T ≤ brownRho δ 0 R w T := by
        filter_upwards [(tendsto_order.mp hw).1 (δ / 2) (by linarith),
          eventually_gt_atTop (0 : ℝ)] with T h hT
        have hh := mul_lt_mul_of_pos_right h hT
        calc
          δ / 2 * T ≤ (T⁻¹ * brownRho δ 0 R w T) * T := hh.le
          _ = brownRho δ 0 R w T := by
            rw [mul_comm T⁻¹, mul_assoc, inv_mul_cancel₀ hT.ne', mul_one]
      exact tendsto_atTop_mono' _ hlin (tendsto_id.const_mul_atTop (by positivity))
    have he := Real.tendsto_exp_atBot.comp
      (hg.const_mul_atTop_of_neg (show -2 * δ < 0 by linarith))
    refine squeeze_zero (fun T => ?_) (fun T => ?_) he
    · exact indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    · exact indicator_le_self' (fun _ _ => (Real.exp_pos _).le) _
  have hlim := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (Eventually.of_forall hm) hb (integrable_const 1) hl
  simpa [F, integral_indicator (measurableSet_alive δ 0 _ R)] using hlim

end CriticalFK.P45

import CriticalFK.F02Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Linarith

/-! Geometry and nonvacuity of the domain used in the transfer statements. -/

noncomputable section

open Complex Filter Metric Set
open scoped Topology

namespace CriticalFK.F02

theorem one_sub_mem_slitPlane {R θ : ℝ} (hθ : 0 < θ) {z : ℂ}
    (hz : z ∈ deltaDomain R θ) : 1 - z ∈ slitPlane := by
  apply mem_slitPlane_iff_arg.mpr
  refine ⟨?_, sub_ne_zero.mpr (Ne.symm hz.2.1)⟩
  intro he
  have ha := hz.2.2
  rw [he, abs_of_pos Real.pi_pos] at ha
  linarith

/-- The definition really is an open analytic continuation domain. -/
theorem isOpen_deltaDomain {R θ : ℝ} (hθ : 0 < θ) : IsOpen (deltaDomain R θ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hsub : ContinuousAt (fun w : ℂ => 1 - w) z := continuousAt_const.sub continuousAt_id
  have ha := (continuousAt_arg (one_sub_mem_slitPlane hθ hz)).comp hsub
  have hnorm : ∀ᶠ w in 𝓝 z, ‖w‖ < R :=
    (continuous_norm.continuousAt).eventually (gt_mem_nhds hz.1)
  have hne : ∀ᶠ w in 𝓝 z, w ≠ (1 : ℂ) := eventually_ne_nhds hz.2.1
  have harg : ∀ᶠ w in 𝓝 z, |arg (1 - w)| < Real.pi - θ :=
    ha.abs.eventually (gt_mem_nhds hz.2.2)
  filter_upwards [hnorm, hne, harg] with w hw hn hwarg using ⟨hw, hn, hwarg⟩

/-- Every point of the open unit disc is inside the indented disc. -/
theorem ball_subset_deltaDomain {R θ : ℝ} (hR : 1 < R) (hθ : θ < Real.pi / 2) :
    ball (0 : ℂ) 1 ⊆ deltaDomain R θ := by
  intro z hz
  have hn : ‖z‖ < 1 := by simpa using hz
  have hre : 0 < (1 - z).re := by
    simp only [sub_re, one_re]
    linarith [re_le_norm z]
  refine ⟨hn.trans hR, ?_, ?_⟩
  · intro he
    simp [he] at hn
  · exact (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)).trans (by linarith)

/-- Analyticity at zero follows from the actual domain hypothesis. -/
theorem analyticAt_zero_of_delta {f : ℂ → ℂ} {R θ : ℝ}
    (hR : 1 < R) (hθ : θ < Real.pi / 2)
    (hf : DifferentiableOn ℂ f (deltaDomain R θ)) : AnalyticAt ℂ f 0 := by
  exact (hf.mono (ball_subset_deltaDomain hR hθ)).analyticAt
    (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1)))

/-- The approach filter in the statements is nontrivial. -/
theorem atSingularity_neBot {R θ : ℝ} (hR : 1 < R) (hθ : θ < Real.pi / 2) :
    (atSingularity R θ).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  apply closure_mono (ball_subset_deltaDomain hR hθ)
  rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
  simp

/-- The logarithmic factor of the regularized model avoids its branch cut. -/
theorem regularized_log_mem_slitPlane {R θ : ℝ} (hR : R < 2) {z : ℂ}
    (hz : z ∈ deltaDomain R θ) : (Real.log 4 : ℂ) - log (1 - z) ∈ slitPlane := by
  have hn : ‖1 - z‖ < 4 := calc
    ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
    _ < 4 := by simpa only [norm_one] using (by linarith [hz.1] : 1 + ‖z‖ < 4)
  have hp : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz.2.1))
  apply Or.inl
  simp only [sub_re, ofReal_re, log_re]
  exact sub_pos.mpr (Real.log_lt_log hp hn)

/-- Models used for finite expansions are holomorphic on the entire domain,
including zero, for all real exponents. -/
theorem differentiableOn_regularizedModel {R θ : ℝ} (hR : R < 2) (hθ : 0 < θ)
    (α β : ℝ) : DifferentiableOn ℂ (regularizedModel α β) (deltaDomain R θ) := by
  intro z hz
  have hd : DifferentiableAt ℂ (fun w : ℂ => 1 - w) z :=
    (differentiableAt_const (1 : ℂ)).sub differentiableAt_id
  have hs := one_sub_mem_slitPlane hθ hz
  have hl := regularized_log_mem_slitPlane hR hz
  exact ((hd.cpow_const hs).mul
    (((differentiableAt_const (Real.log 4 : ℂ)).sub (hd.clog hs)).cpow_const hl)).differentiableWithinAt

end CriticalFK.F02

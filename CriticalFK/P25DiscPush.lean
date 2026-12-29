import CriticalFK.P25DiscRad
import CriticalFK.P25DiscKoebe
import CriticalFK.P25DiscArea
import Mathlib.Analysis.Complex.Schwarz

/-! P25: the image of the weighted disc under a univalent self-map fixing `0`, at the points of
large hyperbolic derivative, is dominated by the weighted disc. -/
noncomputable section
open Set Filter Topology Metric Complex Real MeasureTheory
open scoped ENNReal
namespace CriticalFK.P25.Disc
variable {ψ : ℂ → ℂ}

theorem lintegral_image {s S : Set ℂ} (hs : IsOpen s) (hd : DifferentiableOn ℂ ψ s)
    (hi : InjOn ψ s) (hS : MeasurableSet S) (hSs : S ⊆ s) (f : ℂ → ℝ≥0∞) :
    ∫⁻ y in ψ '' S, f y = ∫⁻ x in S, ENNReal.ofReal (‖deriv ψ x‖ ^ 2) * f (ψ x) := by
  have h : ∀ x ∈ S, HasFDerivWithinAt ψ
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv ψ x)).restrictScalars ℝ) S x := fun x hx =>
    ((hd.differentiableAt (hs.mem_nhds (hSs hx))).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS h (hi.mono hSs)]
  refine setLIntegral_congr_fun hS fun x _ => ?_
  simp only [abs_det]

theorem hyp_cont (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hm : MapsTo ψ (ball 0 1) (ball 0 1)) :
    ContinuousOn (hyp ψ) (ball 0 1) := by
  have h1 : ContinuousOn (deriv ψ) (ball 0 1) := (hd.deriv isOpen_ball).continuousOn
  refine ContinuousOn.div (h1.norm.mul (by fun_prop))
    (continuousOn_const.sub (hd.continuousOn.norm.pow 2)) fun x hx => ?_
  have : ‖ψ x‖ < 1 := by simpa using hm hx
  nlinarith [norm_nonneg (ψ x)]

theorem push (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hi : InjOn ψ (ball 0 1))
    (hm : MapsTo ψ (ball 0 1) (ball 0 1)) (h0 : ψ 0 = 0) {c ρ : ℝ} (hc : 0 < c) (hρ : ρ ≤ 1)
    (Φ : ℂ → ℝ≥0∞) :
    ∫⁻ x in ball 0 ρ ∩ {x | c ≤ hyp ψ x}, ENNReal.ofReal (wt ‖x‖) * Φ (ψ x) ≤
      ENNReal.ofReal ((c ^ 2)⁻¹) * ∫⁻ y in ball 0 ρ, ENNReal.ofReal (wt ‖y‖) * Φ y := by
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball hρ
  set S : Set ℂ := ball 0 ρ ∩ {x | c ≤ hyp ψ x} with hS
  have hSm : MeasurableSet S := by
    have e : S = ball 0 ρ \ (ball 0 1 ∩ hyp ψ ⁻¹' Iio c) := by
      ext x
      constructor
      · exact fun hx => ⟨hx.1, fun h => not_lt.2 (show c ≤ hyp ψ x from hx.2) h.2⟩
      · exact fun hx => ⟨hx.1, show c ≤ hyp ψ x from not_lt.1 fun h => hx.2 ⟨hsub hx.1, h⟩⟩
    rw [e]
    exact measurableSet_ball.diff
      ((hyp_cont hd hm).isOpen_inter_preimage isOpen_ball isOpen_Iio).measurableSet
  have hSs : S ⊆ ball 0 1 := inter_subset_left.trans hsub
  have hSch : ∀ x ∈ ball (0 : ℂ) 1, ‖ψ x‖ ≤ ‖x‖ := fun x hx =>
    Complex.norm_le_norm_of_mapsTo_ball hd (hm.mono_right ball_subset_closedBall) h0 (by simpa using hx)
  have himg : ψ '' S ⊆ ball 0 ρ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff]
    exact (hSch x (hSs hx)).trans_lt (mem_ball_zero_iff.1 hx.1)
  calc _ ≤ ∫⁻ x in S, ENNReal.ofReal ((c ^ 2)⁻¹) *
        (ENNReal.ofReal (‖deriv ψ x‖ ^ 2) * (ENNReal.ofReal (wt ‖ψ x‖) * Φ (ψ x))) := by
        refine setLIntegral_mono' hSm fun x hx => ?_
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        gcongr
        have hx1 : ‖x‖ < 1 := by simpa using hSs hx
        have hy1 := hSch x (hSs hx)
        have hx0 := norm_nonneg (ψ x)
        have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith
        have h2 : 1 - ‖x‖ ^ 2 ≤ 1 - ‖ψ x‖ ^ 2 := by nlinarith
        have h3 : 0 < 1 - ‖ψ x‖ ^ 2 := by linarith
        have h4 : c * (1 - ‖ψ x‖ ^ 2) ≤ ‖deriv ψ x‖ * (1 - ‖x‖ ^ 2) := by
          have := hx.2
          rwa [mem_ofPred_eq, hyp, le_div_iff₀ h3] at this
        have h5 : (c * (1 - ‖ψ x‖ ^ 2)) ^ 2 ≤ (‖deriv ψ x‖ * (1 - ‖x‖ ^ 2)) ^ 2 := by gcongr
        have h6 : c ^ 2 * (1 - ‖ψ x‖ ^ 2) * (1 - ‖x‖ ^ 2) ≤
            ‖deriv ψ x‖ ^ 2 * (1 - ‖x‖ ^ 2) * (1 - ‖x‖ ^ 2) := by
          calc _ ≤ c ^ 2 * (1 - ‖ψ x‖ ^ 2) * (1 - ‖ψ x‖ ^ 2) := by gcongr
            _ = (c * (1 - ‖ψ x‖ ^ 2)) ^ 2 := by ring
            _ ≤ _ := h5
            _ = _ := by ring
        have h7 := le_of_mul_le_mul_right h6 h1
        rw [wt, wt, inv_eq_one_div, div_le_iff₀ h1]
        have e : (c ^ 2)⁻¹ * ‖deriv ψ x‖ ^ 2 * (1 - ‖ψ x‖ ^ 2)⁻¹ * (1 - ‖x‖ ^ 2) =
            (‖deriv ψ x‖ ^ 2 * (1 - ‖x‖ ^ 2)) / (c ^ 2 * (1 - ‖ψ x‖ ^ 2)) := by
          field_simp
        rw [e, le_div_iff₀ (by positivity)]
        linarith
    _ = ENNReal.ofReal ((c ^ 2)⁻¹) * ∫⁻ y in ψ '' S, ENNReal.ofReal (wt ‖y‖) * Φ y := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_image isOpen_ball hd hi hSm hSs]
    _ ≤ _ := by gcongr

end CriticalFK.P25.Disc

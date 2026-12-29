import CriticalFK.P25Disc
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! P25: the area of the image of a univalent map of the disc. -/
noncomputable section
open Set Filter Topology Metric Complex Real MeasureTheory
open scoped ENNReal
namespace CriticalFK.P25.Disc

theorem abs_det (a : ℂ) :
    |((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det| = ‖a‖ ^ 2 := by
  have e : ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det =
      LinearMap.det ((LinearMap.mul ℝ ℂ) a) := by
    rw [ContinuousLinearMap.det]
    congr 1
    ext z; simp [mul_comm]
  have e2 : LinearMap.det ((LinearMap.mul ℝ ℂ) a) = ‖a‖ ^ 2 := by
    have := Algebra.norm_complex_apply a
    rw [Algebra.norm_apply] at this
    rw [← Complex.normSq_eq_norm_sq, ← this]
    rfl
  rw [e, e2, abs_of_nonneg (by positivity)]

theorem lintegral_deriv_sq {ψ : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hd : DifferentiableOn ℂ ψ s)
    (hi : InjOn ψ s) : ∫⁻ x in s, ENNReal.ofReal (‖deriv ψ x‖ ^ 2) = volume (ψ '' s) := by
  have h : ∀ x ∈ s, HasFDerivWithinAt ψ
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv ψ x)).restrictScalars ℝ) s x := fun x hx =>
    ((hd.differentiableAt (hs.mem_nhds hx)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hs.measurableSet h hi]
  refine setLIntegral_congr_fun hs.measurableSet fun x _ => ?_
  rw [abs_det]

theorem area_le {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hi : InjOn ψ (ball 0 1))
    (hm : MapsTo ψ (ball 0 1) (ball 0 1)) :
    ∫⁻ x in ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv ψ x‖ ^ 2) ≤ volume (ball (0 : ℂ) 1) := by
  rw [lintegral_deriv_sq isOpen_ball hd hi]
  exact measure_mono (image_subset_iff.2 hm)

end CriticalFK.P25.Disc

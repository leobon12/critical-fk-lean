import CriticalFK.P201Big
import CriticalFK.P201Touch
import QuantumZipper.Proofs.Complex.JSArea

/-! P201: the hyperbolic area: balls, and the sizes of the images. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal
namespace CriticalFK.P201
open CriticalFK.P25

/-- The hyperbolic area of the half-plane. -/
def hyp : Measure ℂ := (volume.restrict H).withDensity fun z => ENNReal.ofReal (1 / z.im ^ 2)

theorem meas_dens : Measurable fun z : ℂ => ENNReal.ofReal (1 / z.im ^ 2) :=
  ENNReal.measurable_ofReal.comp ((Complex.measurable_im.pow_const 2).const_div 1)

theorem hyp_ball {z₀ : ℂ} (hz : z₀ ∈ H) : ENNReal.ofReal (1 / 9) ≤ hyp (closedBall z₀ (z₀.im / 2)) := by
  have h0 : 0 < z₀.im := hz
  have hsub : ∀ z ∈ closedBall z₀ (z₀.im / 2), z₀.im / 2 ≤ z.im ∧ z.im ≤ 3 / 2 * z₀.im := fun z hz => by
    have h1 := (Complex.abs_im_le_norm (z - z₀)).trans
      (le_of_eq_of_le (dist_eq_norm z z₀).symm (mem_closedBall.1 hz))
    rw [Complex.sub_im, abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hm : MeasurableSet (closedBall z₀ (z₀.im / 2)) := measurableSet_closedBall
  have hH : closedBall z₀ (z₀.im / 2) ⊆ H := fun z hz => by
    have := (hsub z hz).1
    show 0 < z.im
    linarith
  unfold hyp
  rw [withDensity_apply _ hm, Measure.restrict_restrict hm, inter_eq_left.2 hH]
  have h2 : ∫⁻ _ in closedBall z₀ (z₀.im / 2), ENNReal.ofReal (1 / (3 / 2 * z₀.im) ^ 2) ≤
      ∫⁻ z in closedBall z₀ (z₀.im / 2), ENNReal.ofReal (1 / z.im ^ 2) := by
    refine setLIntegral_mono meas_dens fun z hz => ENNReal.ofReal_le_ofReal ?_
    have := hsub z hz
    have h3 : 0 < z.im := by linarith [this.1]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h3.le this.2 2)
  refine le_trans ?_ h2
  rw [setLIntegral_const, Complex.volume_closedBall, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 1 / (3 / 2 * z₀.im) ^ 2 * ((z₀.im / 2) ^ 2 * Real.pi) = Real.pi / 9 := by field_simp; norm_num
  rw [this]; linarith [Real.pi_gt_three]

theorem meas_sz (F : ℂ → ℂ) : Measurable (sz F) := Complex.measurable_im.mul (measurable_deriv F).norm

/-- The area formula. -/
theorem area {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) :
    ∫⁻ z, ENNReal.ofReal (sz F z ^ 2) ∂hyp = volume (F '' H) := by
  refine Eq.trans ?_ (QuantumZipper.JS.volume_image_eq_lintegral_normSq_deriv QuantumZipper.isOpen_H hd hi).symm
  unfold hyp
  have hms : Measurable fun z : ℂ => ENNReal.ofReal (sz F z ^ 2) :=
    ENNReal.measurable_ofReal.comp ((meas_sz F).pow_const 2)
  rw [lintegral_withDensity_eq_lintegral_mul _ meas_dens hms]
  refine setLIntegral_congr_fun QuantumZipper.isOpen_H.measurableSet fun z hz => ?_
  have h0 : 0 < z.im := hz
  show ENNReal.ofReal (1 / z.im ^ 2) * ENNReal.ofReal (sz F z ^ 2) = _
  rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  congr 1
  unfold sz; field_simp

theorem hyp_sigma : SigmaFinite hyp := by
  unfold hyp
  exact SigmaFinite.withDensity_ofReal (fun z : ℂ => 1 / z.im ^ 2)

theorem ae_hyp {p : ℂ → Prop} (h : ∀ z ∈ H, p z) : ∀ᵐ z ∂hyp, p z :=
  (withDensity_absolutelyContinuous _ _).ae_le ((ae_restrict_iff' QuantumZipper.isOpen_H.measurableSet).2
    (ae_of_all _ h))

end CriticalFK.P201

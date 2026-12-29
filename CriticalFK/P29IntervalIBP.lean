import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- Integration by parts with an a.e. derivative of an absolutely continuous
function, and a test vanishing at the two endpoints. -/
theorem interval_integration_by_parts_ac {f g φ ψ : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hφ : AbsolutelyContinuousOnInterval φ a b)
    (ha : φ a = 0) (hb : φ b = 0)
    (hg : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc a b → HasDerivAt f (g t) t)
    (hψ : ∀ t ∈ uIoc a b, HasDerivAt φ (ψ t) t) :
    (∫ t in a..b, ψ t * f t) = -(∫ t in a..b, φ t * g t) := by
  have hh := hφ.integral_mul_deriv_eq_deriv_mul hf
  rw [ha, hb, zero_mul, zero_mul, sub_self, zero_sub] at hh
  have heq : (∫ t in a..b, φ t * deriv f t) = ∫ t in a..b, φ t * g t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hg] with t ht htI
    rw [(ht htI).deriv]
  have heq' : (∫ t in a..b, deriv φ t * f t) = ∫ t in a..b, ψ t * f t := by
    apply intervalIntegral.integral_congr_ae
    exact Eventually.of_forall (fun t ht => by rw [(hψ t ht).deriv])
  rw [heq, heq'] at hh
  linarith

end CriticalFK.P29

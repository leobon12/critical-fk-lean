import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! P610: the normalization used when an area-marked cell is refreshed. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace CriticalFK.P610

/-- A positive finite normalizer permits unbounded, including infinite, test integrals. -/
theorem normalized_mean {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (h0 : (∫⁻ x, w x ∂μ) ≠ 0) (htop : (∫⁻ x, w x ∂μ) ≠ ⊤) (a : ℝ≥0∞) :
    ∫⁻ x, w x / (∫⁻ y, w y ∂μ) * a ∂μ = a := by
  simp only [div_eq_mul_inv, mul_assoc]
  rw [lintegral_mul_const'' _ hw, ← mul_assoc, ENNReal.mul_inv_cancel h0 htop, one_mul]

/-- Normalized resampling preserves every nonnegative test integral. -/
theorem refresh_mean {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (h0 : (∫⁻ x, w x ∂μ) ≠ 0) (htop : (∫⁻ x, w x ∂μ) ≠ ⊤)
    (g : X → ℝ≥0∞) :
    ∫⁻ x, w x / (∫⁻ y, w y ∂μ) * (∫⁻ y, g y ∂μ) ∂μ = ∫⁻ x, g x ∂μ :=
  normalized_mean hw h0 htop _

end CriticalFK.P610

#print axioms CriticalFK.P610.refresh_mean

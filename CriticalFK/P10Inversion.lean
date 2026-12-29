import CriticalFK.P10WindowUniqueness

noncomputable section
open MeasureTheory Set Topology Filter IGBlueprint
open scoped Classical
namespace CriticalFK.P10
open ST2

theorem inversion_jacobian (z : ℂ) : roundInverseJacobian 0 1 1 0 z = 1 := by
  unfold roundInverseJacobian sphericalQuad
  simp only [zero_mul, zero_add, one_mul, add_zero, norm_one, one_pow, sub_self,
    zero_sub, norm_neg, div_one]
  rw [div_self (by positivity : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0), one_pow]

theorem inversion_correction (q : ℝ) : mobiusCorrection q 0 1 1 0 = fun _ => 0 := by
  funext z
  simp only [mobiusCorrection, inversion_jacobian, Real.log_one, mul_zero]

theorem scalarPlane_zero : scalarPlane (0 : HMinusOne) = 0 := by
  ext φ
  rw [scalarPlane_spec]
  rfl

theorem regular_zero : regular ⊤ (fun _ => (0 : ℝ)) = 0 := by
  ext φ
  rw [Lib.N25_2.regular_apply (locallyIntegrableOn_const 0)]
  simp only [zero_mul, integral_zero]
  rfl

theorem localField_zero (H : HMinusOne) : localField 0 H = scalarPlane H := by
  unfold localField
  simp only [zero_div, zero_mul, regular_zero, add_zero]

theorem inversion_regular (q : ℝ) :
    scalarPlane (0 : HMinusOne) = regular ⊤ (mobiusCorrection q 0 1 1 0) := by
  rw [inversion_correction, scalarPlane_zero, regular_zero]

end CriticalFK.P10

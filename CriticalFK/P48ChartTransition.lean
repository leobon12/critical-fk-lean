import CriticalFK.P48ChartBasics

noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

def chartTransition (i j : Bool) (z : ℂ) : ℂ := if i = j then z else z⁻¹

theorem chartCoordinate_chartPoint (i j : Bool) (z : ℂ) :
    chartCoordinate j (chartPoint i z) = chartTransition i j z := by
  rw [chartPoint_homogeneous, chartCoordinate_homogeneous]
  · cases i <;> cases j <;> simp [chartTransition]
  · cases i <;> simp

theorem chartTransition_valid (i j : Bool) {z : ℂ}
    (hz : chartPoint i z ≠ chartPole j) : i = j ∨ z ≠ 0 := by
  cases i <;> cases j
  · exact Or.inl rfl
  · right
    simpa [chartPoint, chartPole, pt] using hz
  · right
    simpa [chartPoint, chartPole, inversion, fractional, pt, pole] using hz
  · exact Or.inl rfl

theorem chartTransition_smoothAt (i j : Bool) {z : ℂ}
    (hz : chartPoint i z ≠ chartPole j) : ContDiffAt ℝ (⊤ : ℕ∞) (chartTransition i j) z := by
  unfold chartTransition
  by_cases hij : i = j
  · simp only [ite_eq_left hij]
    exact contDiffAt_id
  · simp only [ite_eq_right hij]
    exact contDiffAt_id.inv ((chartTransition_valid i j hz).resolve_left hij)

theorem ground_inversion (z : ℂ) (hz : z ≠ 0) :
    ground z⁻¹ = ground z * ‖z‖ ^ 4 := by
  have hn := norm_ne_zero_iff.mpr hz
  unfold ground
  rw [norm_inv]
  field_simp
  ring

theorem inversion_derivative_det (z : ℂ) (hz : z ≠ 0) :
    (fderiv ℝ (fun w : ℂ => w⁻¹) z).toLinearMap.det = ‖z‖⁻¹ ^ 4 := by
  have h := (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
  rw [h.fderiv, det_complex_linear]
  simp [norm_neg, norm_inv, norm_pow]
  ring

theorem chartTransition_jacobian (i j : Bool) {z : ℂ}
    (hz : chartPoint i z ≠ chartPole j) :
    ground (chartTransition i j z) *
      (fderiv ℝ (chartTransition i j) z).toLinearMap.det = ground z := by
  by_cases hij : i = j
  · unfold chartTransition
    simp only [ite_eq_left hij, fderiv_id', ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one]
  · have hne := (chartTransition_valid i j hz).resolve_left hij
    unfold chartTransition
    simp only [ite_eq_right hij]
    rw [ground_inversion z hne, inversion_derivative_det z hne]
    field_simp

end CriticalFK.P48

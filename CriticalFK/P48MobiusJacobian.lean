import CriticalFK.P48TestTransport

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

theorem roundJacobian_mobius (f : Sphere ≃ₜ Sphere) (a b c d : ℂ)
    (hd : a * d - b * c ≠ 0) (he : ∀ x, f x = fractional a b c d x)
    {z : ℂ} (hz : c * z + d ≠ 0) :
    roundJacobian f (pt z) = ground (mobiusLocal a b c d z) / ground z *
      ‖deriv (mobiusLocal a b c d) z‖ ^ 2 := by
  have hf := isMobius_smoothSphereMap f ⟨a, b, c, d, hd, he⟩
  have hchart : chartRead f false false = mobiusLocal a b c d := by
    funext w
    simp only [chartRead, chartCoordinate, Bool.false_eq_true, ite_false, chartPoint, he]
    by_cases hw : c * w + d = 0
    · simp [fractional, pt, pole, hw, mobiusLocal]
    · simp [fractional, pt, hw, mobiusLocal]
  have hvalid : f (pt z) ≠ pole := by rw [he]; simp [fractional, pt, hz, pole]
  have h := roundJacobian_chart hf false false hvalid
  change roundJacobian f (pt z) = _ at h
  rw [h]
  unfold chartJacobian
  rw [hchart, ((mobiusLocal_deriv a b c d z hz).hasFDerivAt.restrictScalars ℝ).fderiv,
    det_complex_linear, (mobiusLocal_deriv a b c d z hz).deriv]

theorem roundJacobian_mobius_inverse_weight (f : Sphere ≃ₜ Sphere) (a b c d : ℂ)
    (hd : a * d - b * c ≠ 0) (he : ∀ x, f x = fractional a b c d x)
    {z : ℂ} (hz : c * z + d ≠ 0) :
    roundJacobian f (pt z) * roundInverseJacobian a b c d z = 1 := by
  rw [roundJacobian_mobius f a b c d hd he hz]
  have h := mobius_round_jacobian a b c d z hd hz
  field_simp [ne_of_gt (ground_pos z)]
  nlinarith [h]

theorem mobius_charge_eq_on (f : Sphere ≃ₜ Sphere) (a b c d : ℂ)
    (hd : a * d - b * c ≠ 0) (he : ∀ x, f x = fractional a b c d x)
    (q : ℝ) {z : ℂ} (hz : c * z + d ≠ 0) :
    q / 2 * Real.log (roundJacobian f (pt z)) = mobiusCorrection q a b c d z := by
  have hJ := isMobius_roundJacobian_pos f ⟨a, b, c, d, hd, he⟩ (pt z)
  have h := roundJacobian_mobius_inverse_weight f a b c d hd he hz
  have hw : roundInverseJacobian a b c d z ≠ 0 := by intro hh; simp [hh] at h
  have hh := congrArg Real.log h
  rw [Real.log_mul (ne_of_gt hJ) hw, Real.log_one] at hh
  unfold mobiusCorrection
  linear_combination (q / 2) * hh

theorem mobius_finite_domain_ae (a b c d : ℂ) (hd : a * d - b * c ≠ 0) :
    ∀ᵐ z : ℂ ∂volume, c * z + d ≠ 0 := by
  obtain ⟨f, he⟩ := exists_frac a b c d hd
  have h := chartDomain_ae f false false
  filter_upwards [h] with z hz
  change f (pt z) ≠ pole at hz
  rw [he] at hz
  by_contra hzero
  exact hz (by simp [frac_pt, hzero])

end CriticalFK.P48

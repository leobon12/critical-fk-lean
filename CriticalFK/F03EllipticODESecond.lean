import CriticalFK.F03EllipticODE

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma elliptic_ode_algebra {σ c s r : ℂ} (hr : r ≠ 0)
    (hr2 : r ^ 2 = σ * c ^ 2 + s ^ 2) (hcs : c ^ 2 + s ^ 2 = 1) :
    2 * σ * (1 - σ) * (-c ^ 2 / (2 * r ^ 3)) - σ * (1 / r) + r =
      -(1 - σ) * ((c ^ 2 - s ^ 2) / r - (1 - σ) * s ^ 2 * c ^ 2 / r ^ 3) := by
  field_simp
  linear_combination
    (r ^ 2 + σ * c ^ 2 + s ^ 2 - σ + (1 - σ) * (c ^ 2 - s ^ 2)) * hr2 +
    σ * (c ^ 2 + s ^ 2) * hcs

/-- The second complete elliptic integral differential identity. -/
theorem complexJminus_ode {σ : ℂ} (hσ : σ ∈ Complex.slitPlane) :
    2 * σ * (1 - σ) * deriv complexJminus σ = σ * complexJminus σ - complexJplus σ := by
  have hn (θ : ℝ) := complexSqrt_ne_zero (ellipticRadicand_ne_zero hσ θ)
  have hc := ellipticRoot_continuous hσ
  have hd : Continuous (fun θ : ℝ => -((cos θ : ℂ) ^ 2) /
      (2 * Complex.sqrt (ellipticRadicand σ θ) ^ 3)) := by
    exact Continuous.div (by fun_prop) ((hc.pow 3).const_mul 2)
      (fun θ => mul_ne_zero (by norm_num) (pow_ne_zero _ (hn θ)))
  have point (θ : ℝ) : 2 * σ * (1 - σ) *
      (-((cos θ : ℂ) ^ 2) / (2 * Complex.sqrt (ellipticRadicand σ θ) ^ 3)) -
      σ * (1 / Complex.sqrt (ellipticRadicand σ θ)) + Complex.sqrt (ellipticRadicand σ θ) =
      -(1 - σ) * ellipticAngularDerivative σ θ :=
    elliptic_ode_algebra (hn θ) (complexSqrt_sq _) (elliptic_cos_sq_add_sin_sq θ)
  have hi : (∫ θ : ℝ in 0..π / 2, 2 * σ * (1 - σ) *
      (-((cos θ : ℂ) ^ 2) / (2 * Complex.sqrt (ellipticRadicand σ θ) ^ 3)) -
      σ * (1 / Complex.sqrt (ellipticRadicand σ θ)) + Complex.sqrt (ellipticRadicand σ θ)) = 0 := by
    calc
      _ = ∫ θ : ℝ in 0..π / 2, -(1 - σ) * ellipticAngularDerivative σ θ :=
        intervalIntegral.integral_congr (fun θ _ => point θ)
      _ = 0 := by
        rw [intervalIntegral.integral_const_mul, integral_ellipticAngularDerivative hσ, mul_zero]
  have hisub : IntervalIntegrable (fun θ : ℝ =>
      2 * σ * (1 - σ) * (-((cos θ : ℂ) ^ 2) / (2 * Complex.sqrt (ellipticRadicand σ θ) ^ 3)) -
      σ * (1 / Complex.sqrt (ellipticRadicand σ θ))) volume 0 (π / 2) := by
    have hci : Continuous (fun θ : ℝ =>
        2 * σ * (1 - σ) * (-((cos θ : ℂ) ^ 2) / (2 * Complex.sqrt (ellipticRadicand σ θ) ^ 3)) -
        σ * (1 / Complex.sqrt (ellipticRadicand σ θ))) := by
      have h := (hd.const_mul (2 * σ * (1 - σ))).sub
        ((ellipticInvRoot_continuous hσ).const_mul σ)
      convert! h using 1
    exact hci.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hisub
    (hc.intervalIntegrable _ _),
    intervalIntegral.integral_sub ((hd.const_mul _).intervalIntegrable _ _)
      (((ellipticInvRoot_continuous hσ).const_mul σ).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  rw [(complexJminus_hasDerivAt hσ).deriv]
  change 2 * σ * (1 - σ) * ((2 / (π : ℂ)) * ∫ θ : ℝ in 0..π / 2,
      -((cos θ : ℂ) ^ 2) / (2 * Complex.sqrt (ellipticRadicand σ θ) ^ 3)) =
    σ * ((2 / (π : ℂ)) * ∫ θ : ℝ in 0..π / 2, 1 / Complex.sqrt (ellipticRadicand σ θ)) -
    (2 / (π : ℂ)) * (∫ θ : ℝ in 0..π / 2, Complex.sqrt (ellipticRadicand σ θ))
  linear_combination (2 / (π : ℂ)) * hi

end CriticalFK.F03

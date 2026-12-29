import CriticalFK.F03EllipticAnalytic
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma ellipticRoot_continuous {σ : ℂ} (hσ : σ ∈ Complex.slitPlane) :
    Continuous (fun θ => Complex.sqrt (ellipticRadicand σ θ)) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  have h := ellipticRadicand_mem_slitPlane hσ θ
  exact (Complex.continuousAt_sqrt (h.imp le_of_lt id)).comp
    (ellipticRadicand_continuous σ).continuousAt

lemma ellipticInvRoot_continuous {σ : ℂ} (hσ : σ ∈ Complex.slitPlane) :
    Continuous (fun θ => 1 / Complex.sqrt (ellipticRadicand σ θ)) :=
  continuous_const.div (ellipticRoot_continuous hσ)
    (fun θ => complexSqrt_ne_zero (ellipticRadicand_ne_zero hσ θ))

lemma elliptic_cos_sq_add_sin_sq (θ : ℝ) : (cos θ : ℂ) ^ 2 + (sin θ : ℂ) ^ 2 = 1 := by
  exact_mod_cast cos_sq_add_sin_sq θ

lemma ellipticRoot_sub_identity {σ : ℂ} (hσ : σ ∈ Complex.slitPlane) (θ : ℝ) :
    1 / Complex.sqrt (ellipticRadicand σ θ) - Complex.sqrt (ellipticRadicand σ θ) =
      2 * (1 - σ) * ((cos θ : ℂ) ^ 2 / (2 * Complex.sqrt (ellipticRadicand σ θ))) := by
  have hn := complexSqrt_ne_zero (ellipticRadicand_ne_zero hσ θ)
  have he : 1 - Complex.sqrt (ellipticRadicand σ θ) ^ 2 = (1 - σ) * (cos θ : ℂ) ^ 2 := by
    rw [complexSqrt_sq]
    unfold ellipticRadicand
    linear_combination -(elliptic_cos_sq_add_sin_sq θ)
  field_simp
  linear_combination he

/-- The first complete elliptic integral differential identity. -/
theorem complexJplus_ode {σ : ℂ} (hσ : σ ∈ Complex.slitPlane) :
    2 * (1 - σ) * deriv complexJplus σ = complexJminus σ - complexJplus σ := by
  have hi : (∫ θ : ℝ in 0..π / 2,
      1 / Complex.sqrt (ellipticRadicand σ θ) - Complex.sqrt (ellipticRadicand σ θ)) =
      2 * (1 - σ) * ∫ θ : ℝ in 0..π / 2,
        (cos θ : ℂ) ^ 2 / (2 * Complex.sqrt (ellipticRadicand σ θ)) := by
    calc
      _ = ∫ θ : ℝ in 0..π / 2, 2 * (1 - σ) *
          ((cos θ : ℂ) ^ 2 / (2 * Complex.sqrt (ellipticRadicand σ θ))) :=
        intervalIntegral.integral_congr (fun θ _ => ellipticRoot_sub_identity hσ θ)
      _ = _ := intervalIntegral.integral_const_mul _ _
  rw [intervalIntegral.integral_sub ((ellipticInvRoot_continuous hσ).intervalIntegrable _ _)
    ((ellipticRoot_continuous hσ).intervalIntegrable _ _)] at hi
  rw [(complexJplus_hasDerivAt hσ).deriv]
  change 2 * (1 - σ) * ((2 / (π : ℂ)) * ∫ θ : ℝ in 0..π / 2,
      (cos θ : ℂ) ^ 2 / (2 * Complex.sqrt (ellipticRadicand σ θ))) =
    (2 / (π : ℂ)) * (∫ θ : ℝ in 0..π / 2, 1 / Complex.sqrt (ellipticRadicand σ θ)) -
    (2 / (π : ℂ)) * (∫ θ : ℝ in 0..π / 2, Complex.sqrt (ellipticRadicand σ θ))
  linear_combination -(2 / (π : ℂ)) * hi

lemma ellipticRadicand_angle_hasDerivAt (σ : ℂ) (θ : ℝ) :
    HasDerivAt (ellipticRadicand σ)
      (2 * (1 - σ) * (sin θ : ℂ) * (cos θ : ℂ)) θ := by
  have hc := (hasDerivAt_cos θ).ofReal_comp
  have hs := (hasDerivAt_sin θ).ofReal_comp
  convert! ((hc.fun_pow 2).const_mul σ).fun_add (hs.fun_pow 2) using 1
  push_cast
  ring

lemma ellipticRoot_angle_hasDerivAt {σ : ℂ} (hσ : σ ∈ Complex.slitPlane) (θ : ℝ) :
    HasDerivAt (fun θ => Complex.sqrt (ellipticRadicand σ θ))
      ((1 - σ) * (sin θ : ℂ) * (cos θ : ℂ) / Complex.sqrt (ellipticRadicand σ θ)) θ := by
  have h := (complexSqrt_hasDerivAt (ellipticRadicand_mem_slitPlane hσ θ)).scomp θ
    (ellipticRadicand_angle_hasDerivAt σ θ)
  convert! h using 1
  simp only [smul_eq_mul]
  ring

def ellipticAngularDerivative (σ : ℂ) (θ : ℝ) : ℂ :=
  ((cos θ : ℂ) ^ 2 - (sin θ : ℂ) ^ 2) / Complex.sqrt (ellipticRadicand σ θ) -
    (1 - σ) * (sin θ : ℂ) ^ 2 * (cos θ : ℂ) ^ 2 / Complex.sqrt (ellipticRadicand σ θ) ^ 3

lemma ellipticAngular_hasDerivAt {σ : ℂ} (hσ : σ ∈ Complex.slitPlane) (θ : ℝ) :
    HasDerivAt (fun θ => (sin θ : ℂ) * (cos θ : ℂ) / Complex.sqrt (ellipticRadicand σ θ))
      (ellipticAngularDerivative σ θ) θ := by
  have hn := complexSqrt_ne_zero (ellipticRadicand_ne_zero hσ θ)
  have h := ((hasDerivAt_sin θ).ofReal_comp.mul (hasDerivAt_cos θ).ofReal_comp).div
    (ellipticRoot_angle_hasDerivAt hσ θ) hn
  convert! h using 1
  unfold ellipticAngularDerivative
  simp only [Pi.mul_apply]
  push_cast
  field_simp
  ring

lemma ellipticAngularDerivative_continuous {σ : ℂ} (hσ : σ ∈ Complex.slitPlane) :
    Continuous (ellipticAngularDerivative σ) := by
  have hc := ellipticRoot_continuous hσ
  have hn := fun θ => complexSqrt_ne_zero (ellipticRadicand_ne_zero hσ θ)
  unfold ellipticAngularDerivative
  exact (Continuous.div (by fun_prop) hc hn).sub
    (Continuous.div (by fun_prop) (hc.pow 3) (fun θ => pow_ne_zero _ (hn θ)))

lemma integral_ellipticAngularDerivative {σ : ℂ} (hσ : σ ∈ Complex.slitPlane) :
    (∫ θ in 0..π / 2, ellipticAngularDerivative σ θ) = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := π / 2) (fun θ _ => ellipticAngular_hasDerivAt hσ θ)
    ((ellipticAngularDerivative_continuous hσ).intervalIntegrable _ _)
  simpa only [sin_pi_div_two, cos_pi_div_two, sin_zero, cos_zero, Complex.ofReal_zero,
    Complex.ofReal_one, mul_zero, zero_mul, zero_div, sub_self] using h

end CriticalFK.F03

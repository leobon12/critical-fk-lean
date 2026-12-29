import CriticalFK.F03ArcWeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma cutParam_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    0 < cutParam a b θ := by
  have hsum := sin_sq_add_cos_sq θ
  unfold cutParam
  rcases eq_or_lt_of_le (sq_nonneg (cos θ)) with h | h
  · have hs : sin θ ^ 2 = 1 := by linarith
    rw [← h, hs]
    simpa using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos ha h) (mul_nonneg hb.le (sq_nonneg _))

lemma angle_resolvent_derivative_algebra {a b c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hN : a * c ^ 2 + b * s ^ 2 ≠ 0)
    (hD : a ^ 2 * c ^ 2 + b ^ 2 * s ^ 2 ≠ 0) :
    1 + 1 / (1 + ((b - a) * s * c / (a * c ^ 2 + b * s ^ 2)) ^ 2) *
      (((b - a) * (c ^ 2 - s ^ 2) * (a * c ^ 2 + b * s ^ 2) -
        (b - a) * s * c * (2 * (b - a) * s * c)) / (a * c ^ 2 + b * s ^ 2) ^ 2) =
      a * b / (a ^ 2 * c ^ 2 + b ^ 2 * s ^ 2) := by
  let N := a * c ^ 2 + b * s ^ 2
  let M := (b - a) * s * c
  let D := a ^ 2 * c ^ 2 + b ^ 2 * s ^ 2
  let K := (b - a) * (c ^ 2 - s ^ 2) * N - M * (2 * (b - a) * s * c)
  have h1 : N ^ 2 + M ^ 2 = D := by
    dsimp [N, M, D]
    linear_combination (a ^ 2 * c ^ 2 + b ^ 2 * s ^ 2) * hcs
  have h2 : D + K = a * b := by
    dsimp [K]
    rw [← h1]
    dsimp [N, M]
    linear_combination (a * b * (c ^ 2 + s ^ 2 + 1)) * hcs
  have hratio : 1 + (M / N) ^ 2 = D / N ^ 2 := by
    field_simp [show N ≠ 0 from hN]
    nlinarith [h1]
  change 1 + 1 / (1 + (M / N) ^ 2) * (K / N ^ 2) = a * b / D
  rw [hratio]
  calc
    _ = (D + K) / D := by
      field_simp [show N ≠ 0 from hN, show D ≠ 0 from hD]
    _ = _ := by rw [h2]

/-- A global primitive without tangent's pole at the upper endpoint. -/
lemma angle_resolvent_hasDerivAt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    HasDerivAt
      (fun θ => θ + arctan ((b - a) * sin θ * cos θ / cutParam a b θ))
      (a * b / cutParam (a ^ 2) (b ^ 2) θ) θ := by
  have hN := cutParam_pos ha hb θ
  have hD := cutParam_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb) θ
  have hnum : HasDerivAt (fun θ => (b - a) * sin θ * cos θ)
      ((b - a) * (cos θ ^ 2 - sin θ ^ 2)) θ := by
    convert! (((hasDerivAt_sin θ).const_mul (b - a)).mul (hasDerivAt_cos θ)) using 1 <;> ring
  have h := (hasDerivAt_id θ).fun_add
    ((hnum.div (cutParam_hasDerivAt a b θ) hN.ne').arctan)
  convert! h using 1
  symm
  exact angle_resolvent_derivative_algebra (cos_sq_add_sin_sq θ) hN.ne' hD.ne'

lemma integral_angle_resolvent_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ θ in 0..π / 2, 1 / cutParam (a ^ 2) (b ^ 2) θ) = π / (2 * a * b) := by
  have hcont : Continuous (fun θ => 1 / cutParam (a ^ 2) (b ^ 2) θ) :=
    continuous_const.div (cutParam_continuous _ _)
      (fun θ => (cutParam_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb) θ).ne')
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := π / 2)
    (fun θ _ => angle_resolvent_hasDerivAt ha hb θ)
    (by simpa only [mul_one_div] using
      (hcont.const_mul (a * b)).intervalIntegrable (μ := volume) 0 (π / 2))
  have he : (fun θ => a * b / cutParam (a ^ 2) (b ^ 2) θ) =
      (fun θ => (a * b) * (1 / cutParam (a ^ 2) (b ^ 2) θ)) := by funext θ; ring
  rw [he, intervalIntegral.integral_const_mul] at hFTC
  simp only [sin_zero, cos_zero, mul_zero, zero_mul, zero_div, arctan_zero, zero_add,
    sin_pi_div_two, cos_pi_div_two, add_zero, sub_zero] at hFTC
  apply (eq_div_iff (by positivity : (2 : ℝ) * a * b ≠ 0)).mpr
  nlinarith [hFTC]

lemma angleAverage_resolvent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    angleAverage (fun θ => 1 / cutParam a b θ) = 1 / sqrt (a * b) := by
  have h := integral_angle_resolvent_sq (sqrt_pos.mpr ha) (sqrt_pos.mpr hb)
  rw [sq_sqrt ha.le, sq_sqrt hb.le] at h
  unfold angleAverage
  rw [h, sqrt_mul ha.le]
  field_simp

end CriticalFK.F03

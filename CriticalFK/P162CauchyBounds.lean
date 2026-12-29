import CriticalFK.P162CauchyGrid
import CriticalFK.F04CauchySemigroup

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162

def cappedSquare (a x : ℝ) : ℝ := min ((x / a) ^ 2) 1

lemma cappedSquare_nonneg (a x : ℝ) : 0 ≤ cappedSquare a x :=
  le_min (sq_nonneg _) zero_le_one

lemma cappedSquare_le_one (a x : ℝ) : cappedSquare a x ≤ 1 := min_le_right _ _

lemma measurable_cappedSquare (a : ℝ) : Measurable (cappedSquare a) := by
  unfold cappedSquare
  fun_prop

lemma cauchy_cap_density {h a : ℝ≥0} (hh : 0 < h) (ha : 0 < a) (x : ℝ) :
    cauchyPDFReal 0 (F04.cauchyTimeScale h) x * cappedSquare a x ≤
      (8 * (h : ℝ) / a) * cauchyPDFReal 0 (F04.cauchyTimeScale a) x := by
  have hh' : (0 : ℝ) < h := hh
  have ha' : (0 : ℝ) < a := ha
  have hp : (Real.pi / 2) ^ 2 ≤ 4 := by
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have he : cappedSquare a x * (x ^ 2 + (Real.pi / 2 * a) ^ 2) ≤
      8 * (x ^ 2 + (Real.pi / 2 * h) ^ 2) := by
    unfold cappedSquare
    by_cases hx : x ^ 2 ≤ (a : ℝ) ^ 2
    · have hx' : (x / (a : ℝ)) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (by positivity)]
        exact hx
      rw [min_eq_left hx', div_pow]
      have hpa : (Real.pi / 2 * (a : ℝ)) ^ 2 ≤ 4 * a ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (a : ℝ))]
      have hn : 0 ≤ x ^ 2 / (a : ℝ) ^ 2 := by positivity
      have hc : x ^ 2 / (a : ℝ) ^ 2 * (a : ℝ) ^ 2 = x ^ 2 :=
        div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hx hn,
        mul_le_mul_of_nonneg_left hpa hn, sq_nonneg (Real.pi / 2 * (h : ℝ))]
    · have hx' : 1 ≤ (x / (a : ℝ)) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        simpa using (not_le.mp hx).le
      rw [min_eq_right hx', one_mul]
      have hpa : (Real.pi / 2 * (a : ℝ)) ^ 2 ≤ 4 * a ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (a : ℝ))]
      nlinarith [sq_nonneg (Real.pi / 2 * (h : ℝ))]
  rw [F04.cauchy_density, F04.cauchy_density]
  have hd1 : 0 < x ^ 2 + (Real.pi / 2 * (h : ℝ)) ^ 2 := by positivity
  have hd2 : 0 < x ^ 2 + (Real.pi / 2 * (a : ℝ)) ^ 2 := by positivity
  calc
    _ = (h : ℝ) * cappedSquare a x / (2 * (x ^ 2 + (Real.pi / 2 * h) ^ 2)) := by ring
    _ ≤ 8 * h / (2 * (x ^ 2 + (Real.pi / 2 * a) ^ 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left he hh'.le]
    _ = _ := by field_simp

/-- A uniform capped second moment, sufficient for both tails and small jumps. -/
lemma cauchy_cap_bound {h a : ℝ≥0} (hh : 0 < h) (ha : 0 < a) :
    (∫ x, cappedSquare a x ∂cauchyMeasure 0 (F04.cauchyTimeScale h)) ≤
      8 * (h : ℝ) / a := by
  rw [F04.Semigroup.integral_density hh]
  have hi := F04.Semigroup.integrable_pdf_mul h (measurable_cappedSquare a)
    (C := 1) (fun x => by rw [abs_of_nonneg (cappedSquare_nonneg _ _)]; exact cappedSquare_le_one _ _)
  calc
    _ ≤ ∫ x, (8 * (h : ℝ) / a) * cauchyPDFReal 0 (F04.cauchyTimeScale a) x :=
      integral_mono hi ((integrable_cauchyPDFReal 0).const_mul _) (cauchy_cap_density hh ha)
    _ = _ := by
      rw [integral_const_mul, integral_cauchyPDFReal_eq_one 0 (F04.SmallBall.scale_ne_zero ha), mul_one]

def truncatedReal (R x : ℝ) : ℝ := if |x| ≤ R then x else 0

lemma measurable_truncatedReal (R : ℝ) : Measurable (truncatedReal R) := by
  exact measurable_id.piecewise (measurableSet_le measurable_id.abs measurable_const) measurable_const

lemma truncatedReal_abs {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |truncatedReal R x| ≤ R := by
  unfold truncatedReal
  split_ifs with hx
  · exact hx
  · simpa using hR

lemma truncatedReal_odd (R x : ℝ) : truncatedReal R (-x) = -truncatedReal R x := by
  simp only [truncatedReal, abs_neg]
  split_ifs <;> simp

lemma cauchy_truncated_mean {h : ℝ≥0} (hh : 0 < h) (R : ℝ) :
    (∫ x, truncatedReal R x ∂cauchyMeasure 0 (F04.cauchyTimeScale h)) = 0 := by
  rw [F04.Semigroup.integral_density hh]
  have H := F04.Semigroup.integral_pdf_reflect h (truncatedReal R)
  simp only [truncatedReal_odd, mul_neg, integral_neg] at H
  linarith

end CriticalFK.P162

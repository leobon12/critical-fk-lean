import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

noncomputable section
open scoped BigOperators

namespace CriticalFK.P07.OU

def covariance (κ s t : ℝ) : ℝ := Real.exp (-κ * |s - t|)
def correlation (κ w : ℝ) : ℝ := Real.exp (-κ * w)
def scale (κ w : ℝ) : ℝ := Real.sqrt (1 - correlation κ w ^ 2)

theorem correlation_pos (κ w : ℝ) : 0 < correlation κ w := Real.exp_pos _

theorem correlation_lt_one {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) :
    correlation κ w < 1 := by
  unfold correlation
  rw [Real.exp_lt_one_iff]
  nlinarith

theorem scale_sq {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) :
    scale κ w ^ 2 = 1 - correlation κ w ^ 2 := by
  apply Real.sq_sqrt
  have hp := correlation_pos κ w
  have hl := correlation_lt_one hκ hw
  nlinarith

theorem scale_pos {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) : 0 < scale κ w := by
  apply Real.sqrt_pos.mpr
  have hp := correlation_pos κ w
  have hl := correlation_lt_one hκ hw
  nlinarith

theorem scale_le_one {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) : scale κ w ≤ 1 := by
  have hs := scale_sq hκ hw
  have hp := scale_pos hκ hw
  nlinarith [sq_nonneg (correlation κ w)]

theorem covariance_self (κ t : ℝ) : covariance κ t t = 1 := by
  simp [covariance]

theorem covariance_symm (κ s t : ℝ) : covariance κ s t = covariance κ t s := by
  simp only [covariance, abs_sub_comm]

theorem covariance_width {w : ℝ} (hw : 0 ≤ w) (κ a : ℝ) :
    covariance κ a (a + w) = correlation κ w := by
  simp [covariance, correlation, show a - (a + w) = -w by ring, abs_of_nonneg hw]

/-- Covariance after whitening each two-endpoint block: the first coordinate
is the left value, the second is `(right - r * left) / sqrt(1-r²)`. -/
def endpointCov (κ w a b : ℝ) : Matrix Bool Bool ℝ := fun i j =>
  match i, j with
  | false, false => covariance κ a b
  | false, true =>
      (covariance κ a (b + w) - correlation κ w * covariance κ a b) / scale κ w
  | true, false =>
      (covariance κ (a + w) b - correlation κ w * covariance κ a b) / scale κ w
  | true, true =>
      (covariance κ (a + w) (b + w) - correlation κ w * covariance κ a (b + w) -
        correlation κ w * covariance κ (a + w) b +
        correlation κ w ^ 2 * covariance κ a b) / scale κ w ^ 2

theorem endpointCov_self {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (a : ℝ) :
    endpointCov κ w a a = 1 := by
  have hs := scale_sq hκ hw
  have hs0 := ne_of_gt (scale_pos hκ hw)
  have he : covariance κ (a + w) a = correlation κ w := by
    rw [covariance_symm, covariance_width hw.le]
  ext i j
  cases i <;> cases j <;>
    simp only [endpointCov, covariance_self, covariance_width hw.le, he, Matrix.one_apply,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · simp
  · simp
  · apply (div_eq_one_iff_eq (pow_ne_zero 2 hs0)).mpr
    nlinarith

theorem cross_covariances {κ w a b : ℝ} (hw : 0 ≤ w) (hab : a + w ≤ b) :
    let r := correlation κ w
    let q := Real.exp (-κ * (b - a - w))
    covariance κ a b = r * q ∧
    covariance κ a (b + w) = r ^ 2 * q ∧
    covariance κ (a + w) b = q ∧
    covariance κ (a + w) (b + w) = r * q := by
  dsimp
  unfold covariance correlation
  rw [abs_of_nonpos (by linarith : a - b ≤ 0),
    abs_of_nonpos (by linarith : a - (b + w) ≤ 0),
    abs_of_nonpos (by linarith : a + w - b ≤ 0),
    abs_of_nonpos (by linarith : a + w - (b + w) ≤ 0)]
  simp only [← Real.exp_add, ← Real.exp_nat_mul]
  constructor
  · congr 1
    ring
  constructor
  · congr 1
    ring
  constructor <;> congr 1 <;> ring

/-- The off-block covariance has rank one. In particular its entries are
bounded by the exponential of minus the gap without a width-dependent loss. -/
theorem endpointCov_ordered {κ w a b : ℝ} (hκ : 0 < κ) (hw : 0 < w)
    (hab : a + w ≤ b) (i j : Bool) :
    endpointCov κ w a b i j =
      if j then 0 else (if i then scale κ w else correlation κ w) *
        Real.exp (-κ * (b - a - w)) := by
  obtain ⟨h00, h01, h10, h11⟩ := cross_covariances hw.le hab (κ := κ)
  have hs := scale_sq hκ hw
  have hs0 := ne_of_gt (scale_pos hκ hw)
  cases i <;> cases j <;> simp only [endpointCov, h00, h01, h10, h11, Bool.false_eq_true,
    ↓reduceIte]
  · have he : correlation κ w ^ 2 * Real.exp (-κ * (b - a - w)) -
        correlation κ w * (correlation κ w * Real.exp (-κ * (b - a - w))) = 0 := by ring
    rw [he, zero_div]
  · apply (div_eq_iff hs0).mpr
    nlinarith [congrArg (fun t : ℝ => t * Real.exp (-κ * (b - a - w))) hs]
  · have he : correlation κ w * Real.exp (-κ * (b - a - w)) -
        correlation κ w * (correlation κ w ^ 2 * Real.exp (-κ * (b - a - w))) -
        correlation κ w * Real.exp (-κ * (b - a - w)) +
        correlation κ w ^ 2 * (correlation κ w * Real.exp (-κ * (b - a - w))) = 0 := by ring
    rw [he, zero_div]

theorem abs_endpointCov_ordered_le {κ w a b : ℝ} (hκ : 0 < κ) (hw : 0 < w)
    (hab : a + w ≤ b) (i j : Bool) :
    |endpointCov κ w a b i j| ≤ Real.exp (-κ * (b - a - w)) := by
  rw [endpointCov_ordered hκ hw hab]
  have hq := Real.exp_pos (-κ * (b - a - w))
  cases j
  · cases i
    · simp only [Bool.false_eq_true, ↓reduceIte,
        abs_of_nonneg (mul_nonneg (correlation_pos κ w).le hq.le)]
      exact mul_le_of_le_one_left hq.le (correlation_lt_one hκ hw).le
    · simp only [Bool.false_eq_true, ↓reduceIte,
        abs_of_nonneg (mul_nonneg (scale_pos hκ hw).le hq.le)]
      exact mul_le_of_le_one_left hq.le (scale_le_one hκ hw)
  · simpa using hq.le

end CriticalFK.P07.OU

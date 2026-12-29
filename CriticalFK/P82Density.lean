import CriticalFK.S03DefsUnits
import Mathlib.Analysis.Complex.Exponential

/-! The inverse exponential density depends on `s²` with a Lipschitz bound which is
uniform on the whole line, and its exact scaling. -/
noncomputable section
open Real
namespace CriticalFK.P82
open S03

/-- The density with parameter `t = s²`. -/
def dd (t y : ℝ) : ℝ := if 0 < y then t/y^2*exp (-t/y) else 0

lemma d_eq (s y : ℝ) : d s y = dd (s^2) y := rfl

lemma cube_exp {z : ℝ} (hz : 0 ≤ z) : z^2*(1+z)*exp (-z) ≤ 8 := by
  have h2 := pow_div_factorial_le_exp z hz 2
  have h3 := pow_div_factorial_le_exp z hz 3
  norm_num [Nat.factorial] at h2 h3
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos z)]
  nlinarith

lemma dd_sub_of_le {t u : ℝ} (ht : 0 < t) (h : t ≤ u) (y : ℝ) :
    |dd u y-dd t y| ≤ 8*(u-t)/t^2 := by
  unfold dd
  split_ifs with hy
  · have h0 : 0 ≤ u-t := sub_nonneg.2 h
    have he : exp (-u/y) ≤ exp (-t/y) := by gcongr
    have hd : exp (-t/y)-exp (-u/y) ≤ (u-t)/y*exp (-t/y) := by
      have h1 := add_one_le_exp (-(u-t)/y)
      have h2 : exp (-u/y) = exp (-(u-t)/y)*exp (-t/y) := by
        rw [← exp_add]; congr 1; ring
      rw [h2]
      have h3 := mul_le_mul_of_nonneg_right h1 (exp_pos (-t/y)).le
      have h4 : (-(u-t)/y+1)*exp (-t/y) = exp (-t/y)-(u-t)/y*exp (-t/y) := by ring
      linarith
    have hs : u/y^2*exp (-u/y)-t/y^2*exp (-t/y) =
        (u-t)/y^2*exp (-u/y)-t/y^2*(exp (-t/y)-exp (-u/y)) := by ring
    have h5 : 0 ≤ (u-t)/y^2*exp (-u/y) := by positivity
    have h6 : 0 ≤ t/y^2*(exp (-t/y)-exp (-u/y)) := mul_nonneg (by positivity) (sub_nonneg.2 he)
    have h7 : (u-t)/y^2*exp (-u/y) ≤ (u-t)/y^2*exp (-t/y) := by gcongr
    have h8 : t/y^2*(exp (-t/y)-exp (-u/y)) ≤ t/y^2*((u-t)/y*exp (-t/y)) := by gcongr
    have h9 := mul_le_mul_of_nonneg_left (cube_exp (z := t/y) (by positivity))
      (show 0 ≤ (u-t)/t^2 by positivity)
    have h10 : (u-t)/t^2*((t/y)^2*(1+t/y)*exp (-(t/y))) =
        (u-t)/y^2*exp (-t/y)+t/y^2*((u-t)/y*exp (-t/y)) := by
      rw [neg_div]; field_simp
    have h11 : (u-t)/t^2*8 = 8*(u-t)/t^2 := by ring
    rw [hs, abs_le]
    constructor <;> linarith [mul_nonneg (show 0 ≤ (u-t)/y^2 by positivity) (exp_pos (-t/y)).le,
      mul_nonneg (show 0 ≤ t/y^2 by positivity)
        (mul_nonneg (show 0 ≤ (u-t)/y by positivity) (exp_pos (-t/y)).le)]
  · have : 0 ≤ u-t := sub_nonneg.2 h
    simp only [sub_self, abs_zero]
    positivity

/-- Dividing the parameter by a ratio `ρ` near one changes the density little,
uniformly in the area variable. -/
lemma dd_div {t ρ : ℝ} (ht : 0 < t) (h1 : 1/2 ≤ ρ) (h2 : ρ ≤ 2) (y : ℝ) :
    |dd (t/ρ) y-dd t y| ≤ 64*|ρ-1|/t := by
  have hρ : 0 < ρ := by linarith
  have hu : t/2 ≤ t/ρ := by gcongr
  rcases le_total ρ 1 with h | h
  · have hle : t ≤ t/ρ := by rw [le_div_iff₀ hρ]; nlinarith
    refine (dd_sub_of_le ht hle y).trans ?_
    rw [abs_of_nonpos (by linarith)]
    have he : 8*(t/ρ-t)/t^2 = 8*(1-ρ)/(ρ*t) := by field_simp
    rw [he, div_le_div_iff₀ (by positivity) ht]
    nlinarith [mul_nonneg (mul_nonneg ht.le (sub_nonneg.2 h)) (show 0 ≤ 8*ρ-1 by linarith)]
  · have hle : t/ρ ≤ t := div_le_self ht.le h
    rw [abs_sub_comm]
    refine (dd_sub_of_le (by positivity) hle y).trans ?_
    rw [abs_of_nonneg (by linarith)]
    have he : 8*(t-t/ρ)/(t/ρ)^2 = 8*(ρ-1)*ρ/t := by field_simp
    rw [he, div_le_div_iff_of_pos_right ht]
    nlinarith

/-- Exact scaling of the limit density `h`. -/
lemma h_scale {m : ℝ} (hm : 0 < m) (y : ℝ) : m*h (m*y) = dd (π^2/(8*m)) y := by
  have hs : (π/sqrt 8)^2 = π^2/8 := by rw [div_pow, sq_sqrt (by norm_num)]
  unfold h
  rw [d_eq, hs]
  unfold dd
  by_cases hy : 0 < y
  · rw [ite_eq_left (mul_pos hm hy), ite_eq_left hy]
    have he : -(π^2/8)/(m*y) = -(π^2/(8*m))/y := by field_simp
    rw [he]
    field_simp
  · rw [ite_eq_right (by rwa [mul_pos_iff_of_pos_left hm]), ite_eq_right hy, mul_zero]

end CriticalFK.P82

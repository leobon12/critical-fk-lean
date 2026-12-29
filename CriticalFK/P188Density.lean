import CriticalFK.S09StatementsReservoir
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.MeanValue

/-! The inverse exponential density `S03.d`: scaling, bound, joint continuity,
and a Lipschitz bound in the perimeter which is uniform in the area. -/
noncomputable section
open Set Filter Topology Real
namespace CriticalFK.P188
open CriticalFK.S03 (d)

lemma d_of_pos {s y : ℝ} (hy : 0 < y) : d s y = s ^ 2 / y ^ 2 * exp (-s ^ 2 / y) := by
  simp [d, hy]

lemma d_of_nonpos {s y : ℝ} (hy : y ≤ 0) : d s y = 0 := by simp [d, not_lt.2 hy]

lemma d_nonneg (s y : ℝ) : 0 ≤ d s y := by
  unfold d; split_ifs <;> positivity

/-- Critical scaling of the density. -/
lemma d_scale {b : ℝ} (hb : 0 < b) (s y : ℝ) : b * d s (b * y) = d (s / sqrt b) y := by
  have hs : (s / sqrt b) ^ 2 = s ^ 2 / b := by rw [div_pow, sq_sqrt hb.le]
  rcases le_or_gt y 0 with hy | hy
  · rw [d_of_nonpos hy, d_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hb.le hy), mul_zero]
  · rw [d_of_pos hy, d_of_pos (mul_pos hb hy), neg_div, neg_div, hs,
      show s ^ 2 / b / y = s ^ 2 / (b * y) by field_simp]
    field_simp

lemma sq_mul_exp_neg {x : ℝ} (hx : 0 ≤ x) : x ^ 2 * exp (-x) ≤ 4 * exp (-2) := by
  have h1 : x / 2 ≤ exp (x / 2 - 1) := by linarith [add_one_le_exp (x / 2 - 1)]
  have h2 : (x / 2) ^ 2 ≤ exp (x - 2) := by
    calc (x / 2) ^ 2 ≤ exp (x / 2 - 1) ^ 2 := by gcongr
      _ = exp (x - 2) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have h3 : exp (x - 2) * exp (-x) = exp (-2) := by rw [← exp_add]; congr 1; ring
  nlinarith [exp_pos (-x), mul_le_mul_of_nonneg_right h2 (exp_pos (-x)).le]

lemma d_le {ulo u v : ℝ} (h0 : 0 < ulo) (hu : ulo ≤ u) :
    d u v ≤ 4 * exp (-2) / ulo ^ 2 := by
  have hu0 := h0.trans_le hu
  rcases le_or_gt v 0 with hv | hv
  · rw [d_of_nonpos hv]; positivity
  · have h := sq_mul_exp_neg (x := u ^ 2 / v) (by positivity)
    calc d u v = (u ^ 2 / v) ^ 2 * exp (-(u ^ 2 / v)) / u ^ 2 := by
          rw [d_of_pos hv, neg_div]; field_simp
      _ ≤ 4 * exp (-2) / u ^ 2 := by gcongr
      _ ≤ _ := by gcongr

lemma d_eq_glue {s y : ℝ} (hs : 0 < s) :
    d s y = (s ^ 2)⁻¹ * ((Polynomial.X ^ 2 : Polynomial ℝ).eval (y / s ^ 2)⁻¹ *
      expNegInvGlue (y / s ^ 2)) := by
  rcases le_or_gt y 0 with hy | hy
  · rw [d_of_nonpos hy, expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hy (by positivity))]
    simp
  · have : 0 < y / s ^ 2 := by positivity
    rw [d_of_pos hy, expNegInvGlue, ite_eq_right (not_le.2 this), neg_div]
    simp only [Polynomial.eval_pow, Polynomial.eval_X, inv_div]
    field_simp

lemma d_continuousOn {ulo : ℝ} (h0 : 0 < ulo) (uhi : ℝ) :
    ContinuousOn (fun uv : ℝ × ℝ => d uv.1 (1 - uv.2)) (Icc ulo uhi ×ˢ Ici 0) := by
  have hpos : ∀ x ∈ Icc ulo uhi ×ˢ Ici (0 : ℝ), (x : ℝ × ℝ).1 ^ 2 ≠ 0 := fun x hx =>
    pow_ne_zero _ (h0.trans_le hx.1.1).ne'
  refine ContinuousOn.congr (f := fun x : ℝ × ℝ => (x.1 ^ 2)⁻¹ *
      ((Polynomial.X ^ 2 : Polynomial ℝ).eval ((1 - x.2) / x.1 ^ 2)⁻¹ *
        expNegInvGlue ((1 - x.2) / x.1 ^ 2))) ?_ fun x hx => d_eq_glue (h0.trans_le hx.1.1)
  refine (ContinuousOn.inv₀ (by fun_prop) hpos).mul ?_
  exact (expNegInvGlue.continuous_polynomial_eval_inv_mul (Polynomial.X ^ 2)).comp_continuousOn
    (ContinuousOn.div (by fun_prop) (by fun_prop) hpos)

/-- The density as a function of the squared perimeter is Lipschitz away from 0,
with a constant which does not depend on the area. -/
lemma d_lipschitz {m s t : ℝ} (hm : 0 < m) (hs' : m ≤ s ^ 2)
    (ht' : m ≤ t ^ 2) (y : ℝ) : |d s y - d t y| ≤ 8 / m ^ 2 * |s ^ 2 - t ^ 2| := by
  rcases le_or_gt y 0 with hy | hy
  · rw [d_of_nonpos hy, d_of_nonpos hy]; simp; positivity
  have key := (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun σ : ℝ => σ / y ^ 2 * exp (-σ / y))
    (f' := fun σ => 1 / y ^ 2 * exp (-σ / y) + σ / y ^ 2 * (exp (-σ / y) * (-1 / y)))
    (C := 8 / m ^ 2) (x := t ^ 2) (y := s ^ 2) ?_ ?_ ht' hs'
  · simpa only [d_of_pos hy, Real.norm_eq_abs] using key
  · intro σ _
    exact (((hasDerivAt_id σ).div_const _).mul
      (((hasDerivAt_id σ).neg.div_const y).exp)).hasDerivWithinAt
  · intro σ hσ
    have hσ0 : 0 < σ := hm.trans_le hσ
    set x := σ / y with hx
    have hx0 : 0 < x := by positivity
    have h2 : x ^ 2 * exp (-x) ≤ 2 := by
      have := pow_div_factorial_le_exp x hx0.le 2
      rw [exp_neg, mul_inv_le_iff₀ (exp_pos x)]
      norm_num [Nat.factorial] at this; linarith
    have h3 : x ^ 3 * exp (-x) ≤ 6 := by
      have := pow_div_factorial_le_exp x hx0.le 3
      rw [exp_neg, mul_inv_le_iff₀ (exp_pos x)]
      norm_num [Nat.factorial] at this; linarith
    have e : 1 / y ^ 2 * exp (-σ / y) + σ / y ^ 2 * (exp (-σ / y) * (-1 / y)) =
        (x ^ 2 * exp (-x) - x ^ 3 * exp (-x)) / σ ^ 2 := by
      rw [neg_div, ← hx, hx]; field_simp; ring
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hσ0 2)]
    have h8 : |x ^ 2 * exp (-x) - x ^ 3 * exp (-x)| ≤ 8 := by
      have a2 : 0 ≤ x ^ 2 * exp (-x) := by positivity
      have a3 : 0 ≤ x ^ 3 * exp (-x) := by positivity
      rw [abs_le]; constructor <;> linarith
    have : m ≤ σ := hσ
    gcongr

end CriticalFK.P188

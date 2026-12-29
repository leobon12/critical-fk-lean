import CriticalFK.F04CauchySemigroup
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Quadratic symmetric-increment bounds from ordinary derivatives. -/

noncomputable section
open MeasureTheory Set

namespace CriticalFK.F04.Semigroup

lemma quadratic_remainder {f d : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x)
    {K : ℝ} (hK : 0 ≤ K) (hL : ∀ x y, |d y - d x| ≤ K * |y - x|) (x y : ℝ) :
    |f y - f x - d x * (y - x)| ≤ K * (y - x) ^ 2 := by
  let R : ℝ → ℝ := fun z => f z - d x * (z - x)
  have hR (z : ℝ) : HasDerivAt R (d z - d x) z := by
    convert! (hd z).sub (((hasDerivAt_id z).sub_const x).const_mul (d x)) using 1 <;>
      first | rfl | ring
  have hb (z : ℝ) (hz : z ∈ uIcc x y) : |d z - d x| ≤ K * |y - x| :=
    (hL x z).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz) hK)
  have h := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := R) (C := K * |y - x|) (fun z _ => (hR z).hasDerivWithinAt)
    (fun z hz => hb z hz) (left_mem_uIcc : x ∈ uIcc x y) right_mem_uIcc
  simp only [R, Real.norm_eq_abs, sub_self, mul_zero, sub_zero] at h
  have he : f y - d x * (y - x) - f x = f y - f x - d x * (y - x) := by ring
  rw [he] at h
  calc
    _ ≤ K * |y - x| * |y - x| := h
    _ = _ := by rw [mul_assoc, ← sq, sq_abs]

theorem secondDifference_quadratic {f d : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x)
    {K : ℝ} (hK : 0 ≤ K) (hL : ∀ x y, |d y - d x| ≤ K * |y - x|) (x u : ℝ) :
    |secondDifference f x u| ≤ (2 * K) * u ^ 2 := by
  have hp := quadratic_remainder hd hK hL x (x + u)
  have hn := quadratic_remainder hd hK hL x (x - u)
  have he : secondDifference f x u =
      (f (x + u) - f x - d x * ((x + u) - x)) +
        (f (x - u) - f x - d x * ((x - u) - x)) := by
    unfold secondDifference
    ring
  rw [he]
  have h := (abs_add_le _ _).trans (add_le_add hp hn)
  exact h.trans_eq (by ring)

theorem secondDifference_of_second_derivative {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {K : ℝ} (hK : 0 ≤ K) (hB : ∀ x, |deriv (deriv f) x| ≤ K) (x u : ℝ) :
    |secondDifference f x u| ≤ (2 * K) * u ^ 2 := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  apply secondDifference_quadratic (fun z => (hf.differentiable (by norm_num) z).hasDerivAt) hK
  intro a b
  exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (h1.differentiable (by norm_num) z).hasDerivAt.hasDerivWithinAt)
    (fun z _ => hB z) (mem_univ a) (mem_univ b)

#print axioms secondDifference_of_second_derivative

end CriticalFK.F04.Semigroup

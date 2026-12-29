import CriticalFK.F04QuadraticDifferences
import CriticalFK.F04PairGenerator
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Compactly supported twice-differentiable functions are generator tests. -/

noncomputable section
open MeasureTheory Set
open scoped NNReal

namespace CriticalFK.F04.Semigroup

lemma quadratic_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Differentiable ℝ f) {L : ℝ≥0}
    (hL : LipschitzWith L (fderiv ℝ f)) (z e : E) (he : ‖e‖ = 1) (u : ℝ) :
    |secondDifference (fun a : ℝ => f (z + a • e)) 0 u| ≤ (2 * (L : ℝ)) * u ^ 2 := by
  let d : ℝ → ℝ := fun a => fderiv ℝ f (z + a • e) e
  have hd (a : ℝ) : HasDerivAt (fun b : ℝ => f (z + b • e)) (d a) a := by
    have h := (hf (z + a • e)).hasFDerivAt.comp_hasDerivAt a
      (((hasDerivAt_id a).smul_const e).const_add z)
    convert! h using 1 <;> simp [d]
  apply secondDifference_quadratic hd L.coe_nonneg
  intro a b
  have h := hL.norm_sub_le (z + b • e) (z + a • e)
  have hab : z + b • e - (z + a • e) = (b - a) • e := by rw [sub_smul]; abel
  rw [hab, norm_smul, Real.norm_eq_abs, he, mul_one] at h
  calc
    |d b - d a| = ‖(fderiv ℝ f (z + b • e) - fderiv ℝ f (z + a • e)) e‖ := rfl
    _ ≤ ‖fderiv ℝ f (z + b • e) - fderiv ℝ f (z + a • e)‖ * ‖e‖ :=
      (fderiv ℝ f (z + b • e) - fderiv ℝ f (z + a • e)).le_opNorm e
    _ ≤ (L : ℝ) * |b - a| := by simpa only [he, mul_one] using h

theorem compact_test_bounds {f : (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) :
    ∃ C K : ℝ, 0 ≤ K ∧ (∀ z, |f z| ≤ C) ∧
      (∀ z u, |leftDifference f z u| ≤ K * u ^ 2) ∧
      (∀ z u, |rightDifference f z u| ≤ K * u ^ 2) := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hf.continuous
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (hs.fderiv ℝ) hd (by norm_num)
  refine ⟨C, 2 * (L : ℝ), by positivity, fun z => hC z, ?_, ?_⟩
  · rintro ⟨x, y⟩ u
    have h := quadratic_line (hf.differentiable (by norm_num)) hL (x, y) (1, 0) (by simp) u
    simpa [leftDifference, secondDifference, Prod.smul_mk, smul_eq_mul, sub_eq_add_neg] using h
  · rintro ⟨x, y⟩ u
    have h := quadratic_line (hf.differentiable (by norm_num)) hL (x, y) (0, 1) (by simp) u
    simpa [rightDifference, secondDifference, Prod.smul_mk, smul_eq_mul, sub_eq_add_neg] using h

#print axioms compact_test_bounds

end CriticalFK.F04.Semigroup

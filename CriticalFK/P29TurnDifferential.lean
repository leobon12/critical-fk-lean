import CriticalFK.P29LinearTurn
import CriticalFK.P29LocalTurn
import Mathlib.Analysis.Calculus.FDeriv.Basic

noncomputable section
open Set Topology Filter Metric

namespace CriticalFK.P29
open S15

/-- A positive local turn excludes a negative determinant at a differentiability point. -/
theorem determinant_nonneg_of_localTurn {f : ℂ → ℂ} {x : ℂ} {A : ℂ →L[ℝ] ℂ}
    (ht : LocalTurn f x (2 * Real.pi * Complex.I)) (hd : HasFDerivAt f A x) :
    0 ≤ (S16.differentialMatrix A).det := by
  by_contra hneg
  have hneg' : (S16.differentialMatrix A).det < 0 := lt_of_not_ge hneg
  obtain ⟨hA, m, hm, hAm⟩ := negative_linear_turn A hneg'
  obtain ⟨R, hR, hturn⟩ := ht
  have herr : ∀ᶠ y in 𝓝 x, ‖f y - f x - A (y - x)‖ ≤ (m / 2) * ‖y - x‖ :=
    hd.isLittleO.bound (half_pos hm)
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp herr
  let r := min R (δ / 2)
  have hr : 0 < r := lt_min hR (half_pos hδ)
  have ht := hturn r hr (min_le_left _ _)
  let η : Curve ℂ := ⟨fun t => f (circleLoop x r t) - f x, ht.continuous⟩
  let γ : Curve ℂ := ⟨fun t => A (circleLoop x r t - x), by fun_prop⟩
  have hγeq : ∀ t, γ t = (r : ℂ) * A (unitLoop t) := by
    intro t
    change A (x + (r : ℂ) * unitLoop t - x) = _
    rw [add_sub_cancel_left, ← Complex.real_smul, map_smul, Complex.real_smul]
  have hnγ : ∀ t, ‖γ t‖ = r * ‖A (unitLoop t)‖ := fun t => by
    rw [hγeq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hγ : HasTurn γ (-(2 * Real.pi * Complex.I)) := by
    have hh := (hasTurn_const (Complex.ofReal_ne_zero.mpr hr.ne')).mul hA
    simpa only [zero_add, ← hγeq] using hh
  have hsmall : ∀ t, ‖η t - γ t‖ < ‖γ t‖ := by
    intro t
    have hdist := circleLoop_dist x hr.le t
    have hδr : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hh := he (show dist (circleLoop x r t) x < δ by rw [hdist]; exact hδr)
    rw [dist_eq_norm] at hdist
    rw [hdist] at hh
    change ‖f (circleLoop x r t) - f x - A (circleLoop x r t - x)‖ < ‖γ t‖
    rw [hnγ]
    have hb := mul_le_mul_of_nonneg_left (hAm t) hr.le
    nlinarith [mul_pos hr hm]
  have hγclosed : γ 1 = γ 0 := by simp only [hγeq, unitLoop_one, unitLoop_zero]
  have hηclosed : η 1 = η 0 := by
    change f (circleLoop x r 1) - _ = f (circleLoop x r 0) - _
    rw [circleLoop_closed]
  have hη := (hasTurn_perturb γ η hγclosed hηclosed hsmall _).mp hγ
  have hp := congrArg Complex.im (ht.unique hη)
  simp at hp
  linarith [Real.pi_pos]

end CriticalFK.P29

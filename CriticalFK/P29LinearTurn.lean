import CriticalFK.P29TurnPerturb
import CriticalFK.P29Definitions

noncomputable section
open Set Topology

namespace CriticalFK.P29
open S15

/-- The complex-linear and conjugate-linear parts of a real linear map. -/
theorem realLinear_complex_parts (A : ℂ →L[ℝ] ℂ) :
    ∃ a b : ℂ, (∀ z, A z = a * z + b * starRingEnd ℂ z) ∧
      (S16.differentialMatrix A).det = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  let a := (A 1 - Complex.I * A Complex.I) / 2
  let b := (A 1 + Complex.I * A Complex.I) / 2
  refine ⟨a, b, ?_, ?_⟩
  · intro z
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      simp [Complex.real_smul, Complex.re_add_im]
    calc A z = z.re • A 1 + z.im • A Complex.I := by
          conv_lhs => rw [hz]
          rw [map_add, map_smul, map_smul]
      _ = a * z + b * starRingEnd ℂ z := by
          apply Complex.ext <;>
            simp [a, b, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im] <;> ring
  · rw [Matrix.det_fin_two, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [S16.differentialMatrix, a, b, Complex.normSq_apply,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]
    ring

/-- A negative determinant gives the clockwise turn and a uniform positive lower bound. -/
theorem negative_linear_turn (A : ℂ →L[ℝ] ℂ)
    (hd : (S16.differentialMatrix A).det < 0) :
    HasTurn (fun t => A (unitLoop t)) (-(2 * Real.pi * Complex.I)) ∧
    ∃ m : ℝ, 0 < m ∧ ∀ t, m ≤ ‖A (unitLoop t)‖ := by
  obtain ⟨a, b, hab, hdet⟩ := realLinear_complex_parts A
  have hlt : ‖a‖ < ‖b‖ := by
    rw [hdet] at hd
    nlinarith [norm_nonneg a, norm_nonneg b]
  have hb : b ≠ 0 := norm_pos_iff.mp ((norm_nonneg a).trans_lt hlt)
  let γ : Curve ℂ := ⟨fun t => b * starRingEnd ℂ (unitLoop t), by fun_prop⟩
  let η : Curve ℂ := ⟨fun t => A (unitLoop t), by fun_prop⟩
  have hγ : HasTurn γ (-(2 * Real.pi * Complex.I)) := by
    simpa [γ] using (hasTurn_const hb).mul conj_unitLoop_hasTurn
  have hnγ : ∀ t, ‖γ t‖ = ‖b‖ := fun t => by
    simp [γ, norm_mul, norm_unitLoop]
  have hpert : ∀ t, ‖η t - γ t‖ < ‖γ t‖ := by
    intro t
    change ‖A (unitLoop t) - b * starRingEnd ℂ (unitLoop t)‖ < _
    rw [hab, add_sub_cancel_right, norm_mul, norm_unitLoop, mul_one, hnγ]
    exact hlt
  refine ⟨(hasTurn_perturb γ η ?_ ?_ hpert _).mp hγ, ‖b‖ - ‖a‖, sub_pos.mpr hlt, ?_⟩
  · simp [γ, unitLoop_one, unitLoop_zero]
  · simp [η, unitLoop_one, unitLoop_zero]
  · intro t
    have he : A (unitLoop t) + -(a * unitLoop t) = b * starRingEnd ℂ (unitLoop t) := by
      rw [hab]; ring
    have hh := norm_add_le (A (unitLoop t)) (-(a * unitLoop t))
    rw [he, norm_neg, norm_mul, norm_mul, norm_unitLoop] at hh
    simp [norm_unitLoop] at hh
    linarith

end CriticalFK.P29

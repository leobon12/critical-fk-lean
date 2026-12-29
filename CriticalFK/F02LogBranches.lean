import CriticalFK.F02Domain

/-! Two logarithm branches whose jump records the coefficient pole. -/

noncomputable section

open Complex Set

namespace CriticalFK.F02

theorem log_neg_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    log (-z) = log z - (Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [log_re]
  · simp [log_im, arg_neg_eq_arg_sub_pi_of_im_pos hz]

theorem log_neg_of_im_neg {z : ℂ} (hz : z.im < 0) :
    log (-z) = log z + (Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [log_re]
  · simp [log_im, arg_neg_eq_arg_add_pi_of_im_neg hz]

theorem log_branch_jump {A B : ℂ} (hA : 0 < A.im) (hB : B.im < 0) :
    log (-B) - log (-A) + log A - log B = 2 * (Real.pi : ℂ) * I := by
  rw [log_neg_of_im_neg hB, log_neg_of_im_pos hA]
  ring

theorem residue_primitive_add_log {F k : ℂ → ℂ} {c z : ℂ}
    (hF : HasDerivAt F (k z - c / z) z) (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => F w + c * log w) (k z) z := by
  convert! hF.add ((hasDerivAt_log hz).const_mul c) using 1
  simp [div_eq_mul_inv]

theorem residue_primitive_add_log_neg {F k : ℂ → ℂ} {c z : ℂ}
    (hF : HasDerivAt F (k z - c / z) z) (hz : -z ∈ slitPlane) :
    HasDerivAt (fun w => F w + c * log (-w)) (k z) z := by
  convert! hF.add ((((hasDerivAt_id z).neg).clog hz).const_mul c) using 1
  simp [div_eq_mul_inv]

theorem continuousOn_coefficient_kernel {U : Set ℂ} {f : ℂ → ℂ}
    (hf : ContinuousOn f U) (hU : ∀ z ∈ U, z ≠ 0) (n : ℕ) :
    ContinuousOn (fun z => f z / z ^ (n + 1)) U := by
  exact hf.div (continuousOn_id.pow _) (fun z hz => pow_ne_zero _ (hU z hz))

end CriticalFK.F02

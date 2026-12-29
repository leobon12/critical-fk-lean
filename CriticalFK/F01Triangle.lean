import CriticalFK.F01Quotient

/-! The geometric coordinates really give a unit equilateral triangle. -/

noncomputable section

namespace CriticalFK.F01

theorem omega_re : omega.re = 1 / 2 := by simp [omega]

theorem omega_im : omega.im = Real.sqrt 3 / 2 := by simp [omega]

theorem norm_omega : ‖omega‖ = 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hn := Complex.sq_norm omega
  rw [Complex.normSq_apply, omega_re, omega_im] at hn
  nlinarith [norm_nonneg omega]

theorem norm_omega_sub_one : ‖omega - 1‖ = 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hn := Complex.sq_norm (omega - 1)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, omega_re,
    Complex.sub_im, Complex.one_im, omega_im, sub_zero] at hn
  nlinarith [norm_nonneg (omega - 1)]

theorem triangleCoord_corner_zero : triangleCoord (corner 0) = 0 := by
  simp [triangleCoord, corner]

theorem triangleCoord_corner_one : triangleCoord (corner 1) = 1 := by
  simp [triangleCoord, corner]

theorem triangleCoord_corner_two : triangleCoord (corner 2) = omega := by
  simp [triangleCoord, corner]

theorem equilateral (i j : Fin 3) (hij : i ≠ j) :
    dist (triangleCoord (corner i)) (triangleCoord (corner j)) = 1 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [dist_eq_norm, triangleCoord_corner_zero, triangleCoord_corner_one,
      triangleCoord_corner_two, norm_omega, norm_omega_sub_one, norm_sub_rev]

theorem triangleCoord_injective : Function.Injective triangleCoord := by
  intro p q h
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp only [triangleCoord, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, omega_im, zero_mul, add_zero, zero_add] at hi
  have hs : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hv : p.val.2 = q.val.2 := by nlinarith
  simp only [triangleCoord, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero, omega_re, hv] at hr
  apply Subtype.ext
  exact Prod.ext (by linarith) hv

theorem triangleCoord_continuous : Continuous triangleCoord := by
  unfold triangleCoord
  fun_prop

end CriticalFK.F01

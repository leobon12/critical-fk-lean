import CriticalFK.F02DomainPrimitives

/-! Elementary polar geometry of the indented coefficient contour. -/

noncomputable section

open Complex Set
open scoped ComplexConjugate

namespace CriticalFK.F02

def polarPoint (r t : ℝ) : ℂ := (r : ℂ) * exp ((t : ℂ) * I)

@[simp] theorem polarPoint_re (r t : ℝ) : (polarPoint r t).re = r * Real.cos t := by
  simp [polarPoint, mul_re, exp_ofReal_mul_I_re]

@[simp] theorem polarPoint_im (r t : ℝ) : (polarPoint r t).im = r * Real.sin t := by
  simp [polarPoint, mul_im, exp_ofReal_mul_I_im]

theorem norm_polarPoint {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖polarPoint r t‖ = r := by
  simp [polarPoint, norm_mul, abs_of_nonneg hr]

theorem exp_log_radius {r : ℝ} (hr : 0 < r) (t : ℝ) :
    exp ((Real.log r : ℂ) + t * I) = polarPoint r t := by
  rw [exp_add, ← ofReal_exp, Real.exp_log hr]
  rfl

theorem polarPoint_two_pi_sub (r t : ℝ) :
    polarPoint r (2 * Real.pi - t) = conj (polarPoint r t) := by
  apply Complex.ext <;> simp [Real.cos_two_pi_sub, Real.sin_two_pi_sub]

theorem polarPoint_neg (r t : ℝ) :
    -polarPoint r t = polarPoint r (t - Real.pi) := by
  apply Complex.ext <;> simp [Real.cos_sub_pi, Real.sin_sub_pi]

theorem arg_polarPoint {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioc (-Real.pi) Real.pi) :
    arg (polarPoint r t) = t := by
  simpa only [polarPoint, exp_mul_I] using arg_mul_cos_add_sin_mul_I hr ht

theorem norm_one_add_polarPoint_sq (r t : ℝ) :
    ‖1 + polarPoint r t‖ ^ 2 = 1 + r ^ 2 + 2 * r * Real.cos t := by
  rw [Complex.sq_norm, normSq_apply]
  simp only [add_re, one_re, polarPoint_re, add_im, one_im, polarPoint_im, zero_add]
  nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (Real.sin t)),
    congrArg (fun x : ℝ => r ^ 2 * x) (Real.cos_sq_add_sin_sq t)]

theorem cos_le_of_mem_long_arc {ψ t : ℝ} (hψ : 0 ≤ ψ)
    (ht : t ∈ Icc ψ (2 * Real.pi - ψ)) : Real.cos t ≤ Real.cos ψ := by
  by_cases hp : t ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hψ hp ht.1
  · rw [← Real.cos_two_pi_sub t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hψ (by linarith) (by linarith [ht.2])

theorem norm_one_add_polarPoint_le {a r ψ t : ℝ}
    (hr : 0 ≤ r) (hra : r ≤ a) (hψ : 0 ≤ ψ) (hψ' : ψ < Real.pi / 2)
    (ht : t ∈ Icc ψ (2 * Real.pi - ψ)) :
    ‖1 + polarPoint r t‖ ≤ ‖1 + polarPoint a ψ‖ := by
  have hc := cos_le_of_mem_long_arc hψ ht
  have hcp : 0 ≤ Real.cos ψ :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ'⟩).le
  have hs : r ^ 2 ≤ a ^ 2 := sq_le_sq₀ hr (hr.trans hra) |>.mpr hra
  have h1 := norm_one_add_polarPoint_sq r t
  have h2 := norm_one_add_polarPoint_sq a ψ
  nlinarith [mul_nonneg hr (sub_nonneg.mpr hc),
    mul_nonneg (sub_nonneg.mpr hra) hcp, norm_nonneg (1 + polarPoint r t),
    norm_nonneg (1 + polarPoint a ψ)]

theorem one_add_polarPoint_mem_deltaDomain {R θ a r ψ t : ℝ}
    (hθ : 0 < θ) (hψ : θ < ψ) (hψ' : ψ < Real.pi / 2)
    (hr : 0 < r) (hra : r ≤ a)
    (houter : ‖1 + polarPoint a ψ‖ < R)
    (ht : t ∈ Icc ψ (2 * Real.pi - ψ)) :
    1 + polarPoint r t ∈ deltaDomain R θ := by
  have hψ0 : 0 < ψ := hθ.trans hψ
  have hp : polarPoint r t ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_polarPoint hr.le]
    exact hr.ne'
  have he : 1 - (1 + polarPoint r t) = -polarPoint r t := by ring
  refine ⟨(norm_one_add_polarPoint_le hr.le hra hψ0.le hψ' ht).trans_lt houter,
    ?_, ?_⟩
  · intro hz
    exact hp (add_right_injective (1 : ℂ) (hz.trans (add_zero 1).symm))
  · rw [he, polarPoint_neg, arg_polarPoint hr ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    rw [abs_lt]
    constructor <;> linarith [ht.1, ht.2]

end CriticalFK.F02

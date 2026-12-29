import MoT.Pf.S01_M2

/-! P1388: a function without zeros on the plane does not turn twice on the circle. -/

noncomputable section
open Set Filter Topology Complex
open scoped ComplexConjugate
namespace CriticalFK.P1388

/-- No function without zeros on the plane turns twice on the circle. -/
theorem no_double (f : ℂ → ℂ) (hf : Continuous f) (h0 : ∀ z, f z ≠ 0)
    (h1 : ∀ z, ‖z‖ = 1 → f z = z ^ 2 * f 1) : False := by
  obtain ⟨L, hL⟩ := MoT.Pf.S01_M2.exists_log_lift ⟨f, hf⟩ h0
  change ∀ z, Complex.exp (L z) = f z at hL
  let h : ℝ → ℝ := fun θ => ((L (Complex.exp (θ * I)) - L 1).im - 2 * θ) / (2 * Real.pi)
  have hc : Continuous h := by fun_prop
  have hi : ∀ θ, ∃ n : ℤ, h θ = n := fun θ => by
    have e : Complex.exp (L (Complex.exp (θ * I)) - L 1 - 2 * (θ * I)) = 1 := by
      rw [Complex.exp_sub, Complex.exp_sub, hL, hL, h1 _ (Complex.norm_exp_ofReal_mul_I θ), two_mul,
        Complex.exp_add]
      field_simp [h0 1, Complex.exp_ne_zero]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    simp only [h, Complex.sub_im]
    rw [div_eq_iff (by positivity)]
    linarith
  have a0 : h 0 = 0 := by simp [h]
  have a1 : h (2 * Real.pi) = -2 := by
    simp only [h]; push_cast; rw [Complex.exp_two_pi_mul_I]; simp; field_simp
  obtain ⟨θ, hθ⟩ := mem_range_of_exists_le_of_exists_ge hc (c := -1 / 2)
    ⟨2 * Real.pi, by rw [a1]; norm_num⟩ ⟨0, by rw [a0]; norm_num⟩
  obtain ⟨n, hn⟩ := hi θ
  have : (2 * n : ℝ) = -1 := by rw [← hn, hθ]; norm_num
  have : 2 * n = -1 := by exact_mod_cast this
  omega

end CriticalFK.P1388

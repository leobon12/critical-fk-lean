import CriticalFK.F02PowerTransfer

/-! The exact inverse-log-square transfer used in display (3.6). -/

noncomputable section
open Complex Filter Asymptotics Set
open scoped Topology
namespace CriticalFK.F02

theorem inverse_log_square_model (z : ℂ) :
    singularModel (-1) (-2) z = ((1-z)*log (1-z)^2)⁻¹ := by
  simp only [singularModel, ofReal_neg, ofReal_one, ofReal_ofNat,
    cpow_neg, cpow_one, cpow_two, neg_sq, mul_inv]

theorem inverse_log_square_model_eventually_ne_zero (R θ : ℝ) :
    ∀ᶠ z in atSingularity R θ, singularModel (-1) (-2) z ≠ 0 := by
  have hc : ContinuousAt (fun z : ℂ => ‖1-z‖) 1 := by fun_prop
  have he : ∀ᶠ z in atSingularity R θ, ‖1-z‖ < 1 :=
    (hc.eventually (gt_mem_nhds (by simp))).filter_mono nhdsWithin_le_nhds
  filter_upwards [he, self_mem_nhdsWithin (s := deltaDomain R θ) (a := (1 : ℂ))] with z hz hd
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr hd.2.1.symm
  have hl : log (1-z) ≠ 0 := by
    intro hh
    have hr := congrArg Complex.re hh
    simp only [log_re, zero_re] at hr
    have hh' := Real.log_neg (norm_pos_iff.mpr hn) hz
    linarith
  rw [inverse_log_square_model]
  exact inv_ne_zero (mul_ne_zero hn (pow_ne_zero _ hl))

theorem transfer_log_inverse_square {f : ℂ → ℂ} {R θ : ℝ} {c : ℂ}
    (hR : 1 < R) (hθ : 0 < θ) (hθ' : θ < Real.pi / 2)
    (hf : DifferentiableOn ℂ f (deltaDomain R θ))
    (h : Tendsto (fun z => f z * (1-z) * (log (1-z))^2)
      (atSingularity R θ) (𝓝 c)) :
    Tendsto (fun n => coefficient f n * (Real.log n : ℂ)^2) atTop (𝓝 c) := by
  have he : (fun z => f z-c*singularModel (-1) (-2) z)
      =o[atSingularity R θ] singularModel (-1) (-2) := by
    apply (isLittleO_iff_tendsto' _).mpr
    · have hh := h.sub_const c
      simp only [sub_self] at hh
      apply hh.congr'
      filter_upwards [inverse_log_square_model_eventually_ne_zero R θ] with z hz
      rw [sub_div, mul_div_cancel_right₀ _ hz, inverse_log_square_model, div_inv_eq_mul]
      ring
    · filter_upwards [inverse_log_square_model_eventually_ne_zero R θ] with z hz
      exact fun hh => False.elim (hz hh)
  have hh := coefficient_power_log_limit hR hθ hθ' hf he
  norm_num only [neg_neg, Real.Gamma_one, ofReal_one, div_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hL : 0 ≤ Real.log (n : ℝ) := (Real.log_pos (by exact_mod_cast hn)).le
  have hs : coefficientScale (-1) (-2) n = ((Real.log n)^2)⁻¹ := by
    norm_num only [coefficientScale, neg_neg, sub_self, Real.rpow_zero, one_mul]
    rw [Real.rpow_neg hL, Real.rpow_two]
  rw [hs, ofReal_inv, ofReal_pow, div_inv_eq_mul]

end CriticalFK.F02

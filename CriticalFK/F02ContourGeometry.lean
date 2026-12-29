import CriticalFK.F02OuterArcGeometry

/-! Domain and logarithm-branch checks for every piece of the contour. -/

noncomputable section

open Complex Set
open scoped Interval ComplexConjugate

namespace CriticalFK.F02

theorem neg_polarPoint_mem_slitPlane {r t : ℝ} (hr : 0 < r)
    (ht : t ∈ Ioo 0 (2 * Real.pi)) : -polarPoint r t ∈ slitPlane := by
  apply mem_slitPlane_iff_arg.mpr
  rw [polarPoint_neg, arg_polarPoint hr ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  refine ⟨by linarith [ht.2], ?_⟩
  apply norm_ne_zero_iff.mp
  rw [norm_polarPoint hr.le]
  exact hr.ne'

theorem one_add_small_polarPoint_mem_slitPlane {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (t : ℝ) : 1 + polarPoint r t ∈ slitPlane := by
  apply Or.inl
  have h := neg_le_of_abs_le (abs_re_le_norm (polarPoint r t))
  rw [norm_polarPoint hr] at h
  simp only [add_re, one_re]
  linarith

theorem one_add_ray_mem_slitPlane {r ψ t : ℝ} (hr : 0 ≤ r)
    (hψ : 0 < ψ) (hψ' : ψ < Real.pi / 2)
    (ht : t = ψ ∨ t = 2 * Real.pi - ψ) : 1 + polarPoint r t ∈ slitPlane := by
  have hc := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ'⟩).le
  apply Or.inl
  rcases ht with rfl | rfl
  all_goals simp only [add_re, one_re, polarPoint_re, Real.cos_two_pi_sub]
            linarith [mul_nonneg hr hc]

theorem hankel_ray_mapsTo {R θ a ρ ψ t : ℝ}
    (hθ : 0 < θ) (hψ : θ < ψ) (hψ' : ψ < Real.pi / 2)
    (ha : 0 < a) (hρ : 0 < ρ) (hρa : ρ < a)
    (houter : ‖1 + polarPoint a ψ‖ < R)
    (ht : t = ψ ∨ t = 2 * Real.pi - ψ) :
    MapsTo (fun x : ℝ => 1 + exp ((x : ℂ) + t * I))
      (uIcc (Real.log ρ) (Real.log a)) (deltaDomain R θ ∩ slitPlane) := by
  have hψ0 := hθ.trans hψ
  have ht' : t ∈ Icc ψ (2 * Real.pi - ψ) := by
    rcases ht with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]
  intro x hx
  rw [uIcc_of_le (Real.log_le_log hρ hρa.le)] at hx
  have hxa : Real.exp x ≤ a := by
    have h := Real.exp_le_exp.mpr hx.2
    rwa [Real.exp_log ha] at h
  have he : exp ((x : ℂ) + t * I) = polarPoint (Real.exp x) t := by
    rw [exp_add, polarPoint, ofReal_exp]
  dsimp only
  rw [he]
  exact ⟨one_add_polarPoint_mem_deltaDomain hθ hψ hψ' (Real.exp_pos x) hxa houter ht',
    one_add_ray_mem_slitPlane (Real.exp_pos x).le hψ0 hψ' ht⟩

theorem hankel_inner_mapsTo {R θ a ρ ψ : ℝ}
    (hθ : 0 < θ) (hψ : θ < ψ) (hψ' : ψ < Real.pi / 2)
    (hρ : 0 < ρ) (hρa : ρ < a) (hρ1 : ρ < 1)
    (houter : ‖1 + polarPoint a ψ‖ < R) :
    MapsTo (fun t : ℝ => 1 + exp ((Real.log ρ : ℂ) + t * I))
      (uIcc ψ (2 * Real.pi - ψ)) (deltaDomain R θ ∩ slitPlane) := by
  intro t ht
  rw [uIcc_of_le (show ψ ≤ 2 * Real.pi - ψ by linarith [Real.pi_pos])] at ht
  dsimp only
  rw [exp_log_radius hρ]
  exact ⟨one_add_polarPoint_mem_deltaDomain hθ hψ hψ' hρ hρa.le houter ht,
    one_add_small_polarPoint_mem_slitPlane hρ.le hρ1 t⟩

theorem hankel_outer_mapsTo {R θ a ψ : ℝ}
    (hθ : 0 < θ) (hψ : θ < ψ) (hψ' : ψ < Real.pi / 2) (ha : 0 < a)
    (houter : ‖1 + polarPoint a ψ‖ < R) :
    MapsTo (fun t : ℝ => (0 : ℂ) + exp ((Real.log ‖1 + polarPoint a ψ‖ : ℂ) + t * I))
      (uIcc (arg (1 + polarPoint a ψ)) (2 * Real.pi - arg (1 + polarPoint a ψ)))
      (deltaDomain R θ ∩ {z | -z ∈ slitPlane}) := by
  have hr : 0 < ‖1 + polarPoint a ψ‖ :=
    lt_trans zero_lt_one (outer_endpoint_norm_gt_one ha (hθ.trans hψ) hψ')
  obtain ⟨hφ, hφ'⟩ := outer_endpoint_arg_bounds ha (hθ.trans hψ) hψ'
  intro t ht
  rw [uIcc_of_le (show arg (1 + polarPoint a ψ) ≤
      2 * Real.pi - arg (1 + polarPoint a ψ) by linarith [Real.pi_pos])] at ht
  simp only [zero_add, exp_log_radius hr]
  exact ⟨outer_arc_mem_deltaDomain hθ hψ hψ' ha houter ht,
    neg_polarPoint_mem_slitPlane hr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

theorem polar_endpoint (z : ℂ) : polarPoint ‖z‖ (arg z) = z :=
  norm_mul_exp_arg_mul_I z

theorem outer_arc_endpoints {a ψ : ℝ} (ha : 0 < a) (hψ : 0 < ψ)
    (hψ' : ψ < Real.pi / 2) :
    exp ((Real.log ‖1 + polarPoint a ψ‖ : ℂ) + arg (1 + polarPoint a ψ) * I) =
        1 + polarPoint a ψ ∧
    exp ((Real.log ‖1 + polarPoint a ψ‖ : ℂ) +
      ((2 * Real.pi - arg (1 + polarPoint a ψ) : ℝ) : ℂ) * I) =
        1 + polarPoint a (2 * Real.pi - ψ) := by
  have hr : 0 < ‖1 + polarPoint a ψ‖ :=
    lt_trans zero_lt_one (outer_endpoint_norm_gt_one ha hψ hψ')
  rw [exp_log_radius hr, exp_log_radius hr, polarPoint_two_pi_sub, polar_endpoint,
    polarPoint_two_pi_sub, map_add, map_one]
  exact ⟨rfl, rfl⟩

end CriticalFK.F02

import CriticalFK.F02PolarGeometry

/-! The long outer arc stays in the indented disc, including where its
distance from the singularity is larger than the ray length. -/

noncomputable section

open Complex Set
open scoped ComplexConjugate

namespace CriticalFK.F02

theorem outer_endpoint_re_im {a ψ : ℝ} (ha : 0 < a)
    (hψ : 0 < ψ) (hψ' : ψ < Real.pi / 2) :
    1 < (1 + polarPoint a ψ).re ∧ 0 < (1 + polarPoint a ψ).im := by
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ'⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi hψ (by linarith [Real.pi_pos])
  simp only [add_re, one_re, polarPoint_re, add_im, one_im, polarPoint_im, zero_add]
  exact ⟨by nlinarith [mul_pos ha hc], mul_pos ha hs⟩

theorem outer_endpoint_norm_gt_one {a ψ : ℝ} (ha : 0 < a)
    (hψ : 0 < ψ) (hψ' : ψ < Real.pi / 2) : 1 < ‖1 + polarPoint a ψ‖ :=
  (outer_endpoint_re_im ha hψ hψ').1.trans_le (re_le_norm _)

theorem outer_endpoint_arg_bounds {a ψ : ℝ} (ha : 0 < a)
    (hψ : 0 < ψ) (hψ' : ψ < Real.pi / 2) :
    0 < arg (1 + polarPoint a ψ) ∧ arg (1 + polarPoint a ψ) < Real.pi / 2 := by
  obtain ⟨hr, hi⟩ := outer_endpoint_re_im ha hψ hψ'
  have hnonneg := arg_nonneg_iff.mpr hi.le
  have hne : arg (1 + polarPoint a ψ) ≠ 0 := by
    intro he
    have hs := norm_mul_sin_arg (1 + polarPoint a ψ)
    rw [he, Real.sin_zero, mul_zero] at hs
    linarith
  exact ⟨lt_of_le_of_ne hnonneg hne.symm,
    arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))⟩

theorem deltaDomain_conj {R θ : ℝ} (hθ : 0 < θ) (hθ' : θ < Real.pi / 2) {z : ℂ} :
    conj z ∈ deltaDomain R θ ↔ z ∈ deltaDomain R θ := by
  rw [deltaDomain_eq_tiltedCaps hθ hθ']
  simp only [tiltedCap, mem_union, mem_setOf_eq, norm_conj, conj_re, conj_im,
    mul_neg, neg_mul, neg_neg]
  exact or_comm

theorem upper_outer_arc_mem_cap {R θ r φ t : ℝ}
    (hθ : 0 < θ) (hθ' : θ < Real.pi / 2) (hr : 0 < r) (hrR : r < R)
    (hφ : 0 < φ) (hcap : polarPoint r φ ∈ tiltedCap R (Real.sin θ) (-Real.cos θ))
    (ht : t ∈ Icc φ Real.pi) :
    polarPoint r t ∈ tiltedCap R (Real.sin θ) (-Real.cos θ) := by
  have he (x : ℝ) : Real.sin θ * (polarPoint r x).re +
      (-Real.cos θ) * (polarPoint r x).im = r * Real.sin (θ - x) := by
    rw [polarPoint_re, polarPoint_im, Real.sin_sub]
    ring
  refine ⟨by simpa only [norm_polarPoint hr.le] using hrR, ?_⟩
  rw [he]
  have hsinθ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  by_cases hθt : θ ≤ t
  · have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (show θ - t ≤ 0 by linarith) (show -Real.pi ≤ θ - t by linarith [ht.2])
    exact (mul_nonpos_of_nonneg_of_nonpos hr.le hs).trans_lt hsinθ
  · have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi / 2) ≤ θ - t by linarith [Real.pi_pos])
      (show θ - φ ≤ Real.pi / 2 by linarith) (show θ - t ≤ θ - φ by linarith [ht.1])
    have hc := hcap.2
    rw [he] at hc
    exact (mul_le_mul_of_nonneg_left hs hr.le).trans_lt hc

theorem outer_endpoint_mem_cap {R θ a ψ : ℝ}
    (hθ : 0 < θ) (hψ : θ < ψ) (hψ' : ψ < Real.pi / 2) (ha : 0 < a)
    (houter : ‖1 + polarPoint a ψ‖ < R) :
    1 + polarPoint a ψ ∈ tiltedCap R (Real.sin θ) (-Real.cos θ) := by
  have hs := Real.sin_neg_of_neg_of_neg_pi_lt
    (show θ - ψ < 0 by linarith) (show -Real.pi < θ - ψ by linarith [Real.pi_pos])
  refine ⟨houter, ?_⟩
  simp only [add_re, one_re, polarPoint_re, add_im, one_im, polarPoint_im, zero_add]
  have he := Real.sin_sub θ ψ
  nlinarith [mul_neg_of_pos_of_neg ha hs]

theorem outer_arc_mem_deltaDomain {R θ a ψ t : ℝ}
    (hθ : 0 < θ) (hψ : θ < ψ) (hψ' : ψ < Real.pi / 2) (ha : 0 < a)
    (houter : ‖1 + polarPoint a ψ‖ < R)
    (ht : t ∈ Icc (arg (1 + polarPoint a ψ)) (2 * Real.pi - arg (1 + polarPoint a ψ))) :
    polarPoint ‖1 + polarPoint a ψ‖ t ∈ deltaDomain R θ := by
  have hθ' : θ < Real.pi / 2 := hψ.trans hψ'
  have hr : 0 < ‖1 + polarPoint a ψ‖ :=
    lt_trans zero_lt_one (outer_endpoint_norm_gt_one ha (hθ.trans hψ) hψ')
  have hφ := (outer_endpoint_arg_bounds ha (hθ.trans hψ) hψ').1
  have hcap : polarPoint ‖1 + polarPoint a ψ‖ (arg (1 + polarPoint a ψ)) ∈
      tiltedCap R (Real.sin θ) (-Real.cos θ) := by
    rw [polarPoint, norm_mul_exp_arg_mul_I]
    exact outer_endpoint_mem_cap hθ hψ hψ' ha houter
  by_cases htp : t ≤ Real.pi
  · rw [deltaDomain_eq_tiltedCaps hθ hθ']
    exact Or.inr (upper_outer_arc_mem_cap hθ hθ' hr houter hφ hcap ⟨ht.1, htp⟩)
  · have hm : polarPoint ‖1 + polarPoint a ψ‖ (2 * Real.pi - t) ∈ deltaDomain R θ := by
      rw [deltaDomain_eq_tiltedCaps hθ hθ']
      exact Or.inr (upper_outer_arc_mem_cap hθ hθ' hr houter hφ hcap
        ⟨by linarith [ht.2], by linarith⟩)
    rw [polarPoint_two_pi_sub, deltaDomain_conj hθ hθ'] at hm
    exact hm

end CriticalFK.F02

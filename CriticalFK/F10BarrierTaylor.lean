import CriticalFK.F10BarrierIntegral
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform quadratic control for small increments of the power barrier. -/
noncomputable section
open Set
namespace CriticalFK.F10

theorem scalar_first_order_remainder_le {f f₁ f₂ : ℝ → ℝ} {a K : ℝ}
    (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hf : ∀ u ∈ Icc (-a) a, HasDerivAt f (f₁ u) u)
    (hf₁ : ∀ u ∈ Icc (-a) a, HasDerivAt f₁ (f₂ u) u)
    (hf₂ : ∀ u ∈ Icc (-a) a, |f₂ u| ≤ K)
    {t : ℝ} (ht : |t| ≤ a) :
    |f t - f 0 - f₁ 0 * t| ≤ K * t ^ 2 := by
  have hzero : (0 : ℝ) ∈ Icc (-a) a := ⟨by linarith, ha⟩
  have hmem : t ∈ Icc (-a) a := abs_le.mp ht
  have hdiff (u : ℝ) (hu : u ∈ Icc (-a) a) : |f₁ u - f₁ 0| ≤ K * |u| := by
    have h := (convex_Icc (-a) a).norm_image_sub_le_of_norm_deriv_le
      (fun v hv => (hf₁ v hv).differentiableAt)
      (fun v hv => by rw [(hf₁ v hv).deriv, Real.norm_eq_abs]; exact hf₂ v hv)
      hzero hu
    simpa [Real.norm_eq_abs] using h
  let g : ℝ → ℝ := fun u => f u - f 0 - f₁ 0 * u
  have hseg : uIcc (0 : ℝ) t ⊆ Icc (-a) a :=
    uIcc_subset_Icc hzero hmem
  have hd (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) t) : HasDerivAt g (f₁ u - f₁ 0) u := by
    convert! ((hf u (hseg hu)).sub_const (f 0)).sub
      ((hasDerivAt_id u).const_mul (f₁ 0)) using 1 <;> simp [g]
  have hb (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) t) : ‖deriv g u‖ ≤ K * |t| := by
    rw [(hd u hu).deriv, Real.norm_eq_abs]
    apply (hdiff u (hseg hu)).trans
    apply mul_le_mul_of_nonneg_left _ hK
    rcases mem_uIcc.mp hu with hu | hu
    · rw [abs_of_nonneg hu.1, abs_of_nonneg (hu.1.trans hu.2)]
      exact hu.2
    · rw [abs_of_nonpos hu.2, abs_of_nonpos (hu.1.trans hu.2)]
      linarith
  have h := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hd u hu).differentiableAt) hb (left_mem_uIcc) (right_mem_uIcc)
  simpa [g, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] using h

theorem power_barrier_quadratic_remainder (lambda : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, |t| ≤ 1 / 2 →
      |(1 + t) ^ (-lambda) - 1 + lambda * t| ≤ K * t ^ 2 := by
  let f : ℝ → ℝ := fun u => (1 + u) ^ (-lambda)
  let f₁ : ℝ → ℝ := fun u => (-lambda) * (1 + u) ^ (-lambda - 1)
  let f₂ : ℝ → ℝ := fun u => (-lambda) * (-lambda - 1) * (1 + u) ^ (-lambda - 1 - 1)
  have hpos (u : ℝ) (hu : u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) : 0 < 1 + u := by
    linarith [hu.1]
  have hf : ∀ u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt f (f₁ u) u := by
    intro u hu
    simpa [f, f₁] using ((hasDerivAt_id u).const_add 1).rpow_const
      (p := -lambda) (Or.inl (ne_of_gt (hpos u hu)))
  have hf₁ : ∀ u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt f₁ (f₂ u) u := by
    intro u hu
    simpa [f₁, f₂, mul_assoc] using
      (((hasDerivAt_id u).const_add 1).rpow_const
        (p := -lambda - 1) (Or.inl (ne_of_gt (hpos u hu)))).const_mul (-lambda)
  have hc : ContinuousOn f₂ (Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    apply ContinuousOn.const_mul
    apply (continuousOn_const.add continuousOn_id).rpow_const
    intro u hu
    exact Or.inl (ne_of_gt (hpos u hu))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max 1 C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro t ht
  have h := scalar_first_order_remainder_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by positivity : (0 : ℝ) ≤ max 1 C) hf hf₁
    (fun u hu => (hC u hu).trans (le_max_right _ _)) ht
  simpa [f, f₁, sub_eq_add_neg] using h

end CriticalFK.F10

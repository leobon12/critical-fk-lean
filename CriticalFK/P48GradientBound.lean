import CriticalFK.P48SmoothJet

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

theorem sphereFunction_gradient_bound_explicit (g : Sphere → ℝ)
    (hg : SmoothSphereFunction g) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i : Bool, ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖fderiv ℝ (fun w => g (chartPoint i w)) z‖ ≤ C) (z : ℂ) :
    ‖fderiv ℝ (fun w => g (pt w)) z‖ ^ 2 ≤ C ^ 2 * ground z := by
  let v : ℂ → ℝ := fun z => g (chartPoint true z)
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := hg.2 true
  by_cases hz : ‖z‖ ≤ 1
  · have hD := hC false z hz
    have hG : 1 ≤ ground z := by
      unfold ground
      apply (le_div_iff₀ (by positivity)).mpr
      have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      have hh := pow_le_pow_left₀ (show 0 ≤ 1 + ‖z‖ ^ 2 by positivity)
        (show 1 + ‖z‖ ^ 2 ≤ 2 by linarith) 2
      nlinarith only [hh]
    exact ((sq_le_sq₀ (norm_nonneg _) hC0).mpr hD).trans
      (le_mul_of_one_le_right (sq_nonneg _) hG)
  · have hz1 : 1 < ‖z‖ := lt_of_not_ge hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hz1)
    have hzi : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hz1.le
    have he : (fun w => g (pt w)) =ᶠ[𝓝 z] fun w => v w⁻¹ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz0] with w hw
      exact congrArg g (chartPoint_inverse w hw).symm
    have hd := (hv.differentiable (by simp) z⁻¹).hasFDerivAt.comp z
      ((hasDerivAt_inv hz0).hasFDerivAt.restrictScalars ℝ)
    have hD : ‖fderiv ℝ (fun w => g (pt w)) z‖ ≤ C * (‖z‖ ^ 2)⁻¹ := by
      rw [he.fderiv_eq]
      change ‖fderiv ℝ (v ∘ Inv.inv) z‖ ≤ _
      rw [hd.fderiv]
      calc
        _ ≤ ‖fderiv ℝ v z⁻¹‖ *
            ‖((ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ C * (‖z‖ ^ 2)⁻¹ := by
          rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton,
            norm_neg, norm_inv, norm_pow]
          exact mul_le_mul_of_nonneg_right
            (hC true z⁻¹ hzi)
            (by positivity)
    have hG : ((‖z‖ ^ 2)⁻¹) ^ 2 ≤ ground z := by
      unfold ground
      rw [inv_eq_one_div, div_pow, one_pow]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hs : 1 ≤ ‖z‖ ^ 2 := by nlinarith
      nlinarith [sq_nonneg (‖z‖ ^ 2 - 1)]
    have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (by positivity))).mpr hD
    rw [mul_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hG (sq_nonneg _))

end CriticalFK.P48

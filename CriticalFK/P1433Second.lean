import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Basic

/-! P1433: second differences of a smooth function with compact support, with all derivatives. -/
noncomputable section
open Set Filter Topology
namespace CriticalFK.P1433

section
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Second difference. -/
def sd (H : E → G) (v p : E) : G := H (p + v) + H (p - v) - (2 : ℝ) • H p

theorem sd_bound {H : E → G} (hH : ContDiff ℝ 2 H) (hc : HasCompactSupport H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v p, ‖sd H v p‖ ≤ C * ‖v‖ ^ 2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
  obtain ⟨L, hL⟩ := h1.lipschitzWith_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ)) one_ne_zero
  have hd := hH.differentiable two_ne_zero
  refine ⟨2 * L, by positivity, fun v p => ?_⟩
  let φ : E → G := fun u => H (p + u) + H (p - u) - (2 : ℝ) • H p
  have h2 : ∀ u, HasFDerivAt φ (fderiv ℝ H (p + u) - fderiv ℝ H (p - u)) u := by
    intro u
    have a1 := (hd (p + u)).hasFDerivAt.comp u ((hasFDerivAt_id u).const_add p)
    have a2 := (hd (p - u)).hasFDerivAt.comp u ((hasFDerivAt_id u).const_sub p)
    have := (a1.add a2).sub_const ((2 : ℝ) • H p)
    refine this.congr_fderiv ?_
    ext x
    simp [sub_eq_add_neg]
  have h3 : ∀ u ∈ Metric.closedBall (0 : E) ‖v‖, ‖fderiv ℝ H (p + u) - fderiv ℝ H (p - u)‖ ≤ 2 * L * ‖v‖ := by
    intro u hu
    have := hL.dist_le_mul (p + u) (p - u)
    rw [dist_eq_norm, dist_eq_norm] at this
    have e : p + u - (p - u) = (2 : ℝ) • u := by rw [two_smul]; abel
    rw [e, norm_smul, Real.norm_eq_abs, abs_two] at this
    have hu' : ‖u‖ ≤ ‖v‖ := by simpa using hu
    have hL0 : (0 : ℝ) ≤ L := L.2
    nlinarith [mul_le_mul_of_nonneg_left hu' hL0]
  have h4 := (convex_closedBall (0 : E) ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u _ => (h2 u).hasFDerivWithinAt) h3 (Metric.mem_closedBall_self (norm_nonneg v))
    (show v ∈ Metric.closedBall (0 : E) ‖v‖ by simp)
  have h0 : φ 0 = 0 := by simp [φ, two_smul]
  rw [h0, sub_zero, sub_zero] at h4
  calc ‖sd H v p‖ ≤ 2 * L * ‖v‖ * ‖v‖ := h4
    _ = _ := by ring

theorem iteratedFDeriv_sd {F : E → G} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (v : E) (k : ℕ) (p : E) :
    iteratedFDeriv ℝ k (sd F v) p = sd (iteratedFDeriv ℝ k F) v p := by
  have hk : ContDiff ℝ k F := hF.of_le (by exact_mod_cast le_top)
  have a1 : ContDiff ℝ k fun p => F (p + v) := hk.comp (contDiff_id.add contDiff_const)
  have a2 : ContDiff ℝ k fun p => F (p - v) := hk.comp (contDiff_id.sub contDiff_const)
  have a3 : ContDiff ℝ k fun p => (2 : ℝ) • F p := hk.const_smul _
  have e : sd F v = ((fun p => F (p + v)) + fun p => F (p - v)) - fun p => (2 : ℝ) • F p := rfl
  rw [e, iteratedFDeriv_sub_apply (f := (fun p => F (p + v)) + fun p => F (p - v)) (a1.add a2).contDiffAt a3.contDiffAt,
    iteratedFDeriv_add_apply a1.contDiffAt a2.contDiffAt, iteratedFDeriv_comp_add_right,
    iteratedFDeriv_comp_sub, iteratedFDeriv_const_smul_apply' hk.contDiffAt]
  rfl

end

/-- All derivatives of the second difference in the parameter are of second order. -/
theorem slice_bound {F : ℝ × ℂ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : HasCompactSupport F) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m h : ℝ) (w : ℂ),
      ‖iteratedFDeriv ℝ k (fun w => F (m + h, w) + F (m - h, w) - 2 * F (m, w)) w‖ ≤ C * h ^ 2 := by
  have h2 : ContDiff ℝ 2 (iteratedFDeriv ℝ k F) :=
    (hF.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_top)).of_le (by simp)
  obtain ⟨C, hC, hb⟩ := sd_bound h2 (hc.iteratedFDeriv k)
  refine ⟨C, hC, fun m h w => ?_⟩
  let v : ℝ × ℂ := (h, 0)
  have hs : ContDiff ℝ (⊤ : ℕ∞) (sd F v) := by
    unfold sd
    exact ((hF.comp (contDiff_id.add contDiff_const)).add (hF.comp (contDiff_id.sub contDiff_const))).sub
      (hF.const_smul _)
  let J : ℝ × ℂ → ℝ := fun p => sd F v (p + (m, 0))
  have hJ : ContDiff ℝ (⊤ : ℕ∞) J := hs.comp (contDiff_id.add contDiff_const)
  have e : (fun w => F (m + h, w) + F (m - h, w) - 2 * F (m, w)) = J ∘ ContinuousLinearMap.inr ℝ ℝ ℂ := by
    funext w
    simp [J, sd, v]
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hJ w (by exact_mod_cast le_top)]
  have h5 : ‖(ContinuousLinearMap.inr ℝ ℝ ℂ)‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℂ
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h6 : ∏ _i : Fin k, ‖(ContinuousLinearMap.inr ℝ ℝ ℂ)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => h5
  have h7 : ‖iteratedFDeriv ℝ k J (ContinuousLinearMap.inr ℝ ℝ ℂ w)‖ ≤ C * h ^ 2 := by
    change ‖iteratedFDeriv ℝ k (fun p => sd F v (p + (m, 0))) _‖ ≤ _
    rw [iteratedFDeriv_comp_add_right, iteratedFDeriv_sd hF]
    refine (hb _ _).trans (le_of_eq ?_)
    simp [v, Prod.norm_def]
  calc _ ≤ C * h ^ 2 * 1 := mul_le_mul h7 h6 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = _ := mul_one _

end CriticalFK.P1433

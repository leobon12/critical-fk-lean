import CriticalFK.S01DefsPullback

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

theorem chartPoint_inverse (z : ℂ) (hz : z ≠ 0) : chartPoint true z⁻¹ = pt z := by
  simp [chartPoint, inversion, fractional, pt, inv_ne_zero hz]

theorem sphereFunction_gradient_bound (g : Sphere → ℝ) (hg : SmoothSphereFunction g) :
    ∃ C ≥ 0, ∀ z, ‖fderiv ℝ (fun w => g (pt w)) z‖ ^ 2 ≤ C * ground z := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun z => g (pt z)) := hg.2 false
  let v : ℂ → ℝ := fun z => g (chartPoint true z)
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := hg.2 true
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hu.continuous_fderiv (by simp)).continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hv.continuous_fderiv (by simp)).continuousOn
  let C : ℝ := max 0 (max A B)
  have hC : 0 ≤ C := le_max_left _ _
  have hAC : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hBC : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C ^ 2, sq_nonneg _, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ 1
  · have hD := (hA z (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)).trans hAC
    have hG : 1 ≤ ground z := by
      unfold ground
      apply (le_div_iff₀ (by positivity)).mpr
      have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      have hh := pow_le_pow_left₀ (show 0 ≤ 1 + ‖z‖ ^ 2 by positivity)
        (show 1 + ‖z‖ ^ 2 ≤ 2 by linarith) 2
      nlinarith only [hh]
    exact ((sq_le_sq₀ (norm_nonneg _) hC).mpr hD).trans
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
            ((hB z⁻¹ (by simpa only [Metric.mem_closedBall, dist_zero_right] using hzi)).trans hBC)
            (by positivity)
    have hG : ((‖z‖ ^ 2)⁻¹) ^ 2 ≤ ground z := by
      unfold ground
      rw [inv_eq_one_div, div_pow, one_pow]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hs : 1 ≤ ‖z‖ ^ 2 := by nlinarith
      nlinarith [sq_nonneg (‖z‖ ^ 2 - 1)]
    have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (by positivity))).mpr hD
    rw [mul_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hG (sq_nonneg _))

theorem sphereFunctionJet_continuous (g : Sphere → ℝ) (hg : SmoothSphereFunction g) :
    Continuous (sphereFunctionJet g) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun z => g (pt z)) := hg.2 false
  have hd := hu.continuous_fderiv (by simp)
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (Real.continuous_sqrt.comp ground_continuous).mul hu.continuous
  · exact hd.clm_apply continuous_const
  · exact hd.clm_apply continuous_const

theorem sphereFunctionJet_norm_sq (g : Sphere → ℝ) (z : ℂ) :
    ‖sphereFunctionJet g z‖ ^ 2 =
      ground z * g (pt z) ^ 2 + ‖fderiv ℝ (fun w => g (pt w)) z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, complex_dual_norm_sq]
  simp only [sphereFunctionJet, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [mul_pow, Real.sq_sqrt (ground_pos z).le]

theorem smoothSphereFunction_jet_memLp (g : Sphere → ℝ) (hg : SmoothSphereFunction g) :
    MemLp (sphereFunctionJet g) 2 volume := by
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hg.1.continuousOn
  have hA0 : 0 ≤ A := (norm_nonneg (g pole)).trans (hA pole (mem_univ _))
  obtain ⟨B, hB0, hB⟩ := sphereFunction_gradient_bound g hg
  have hc := sphereFunctionJet_continuous g hg
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  apply (integrable_ground.const_mul (A ^ 2 + B)).mono' ((hc.norm.pow 2).aestronglyMeasurable)
  apply Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change ‖sphereFunctionJet g z‖ ^ 2 ≤ _
  rw [sphereFunctionJet_norm_sq]
  have hv : g (pt z) ^ 2 ≤ A ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) hA0).mpr (hA (pt z) (mem_univ _))
  nlinarith [mul_le_mul_of_nonneg_left hv (ground_pos z).le, hB z]

end CriticalFK.P48

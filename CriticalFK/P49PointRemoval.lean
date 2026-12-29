import CriticalFK.P49Sobolev
import IGBlueprint.Lib.N25_1FinPolar

/-! The P10 point-removal argument on the existing ST2 declarations. -/
noncomputable section
open MeasureTheory Set Topology Filter IGBlueprint
open scoped Classical
namespace CriticalFK.P49
open ST2 Lib.N25_1Fin InteractingSLE.Sec6
open P10 (mulTestCLM mulTestCLM_apply)

theorem complex_dual_norm_sq (L : ℂ →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = (L 1) ^ 2 + (L Complex.I) ^ 2 := by
  simpa [Complex.coe_orthonormalBasisOneI, Fin.sum_univ_two] using
    Complex.orthonormalBasisOneI.norm_dual L

theorem test_mass_integrable (φ : PlaneTest) : Integrable (fun z => ground z * φ z ^ 2) :=
  (ground_continuous.mul (φ.continuous.pow 2)).integrable_of_hasCompactSupport
    (by
      simp only [pow_two]
      exact φ.hasCompactSupport.mul_right.mul_left)

theorem test_gradient_integrable (φ : PlaneTest) :
    Integrable (fun z => ‖fderiv ℝ (fun w => φ w) z‖ ^ 2) :=
  ((φ.contDiff.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
    (by
      simp only [pow_two]
      exact (φ.hasCompactSupport.fderiv (𝕜 := ℝ)).norm.mul_right)

theorem hOneTest_norm_energy (φ : PlaneTest) :
    ‖hOneTest φ‖ ^ 2 =
      (∫ z : ℂ, ground z * φ z ^ 2) + ∫ z : ℂ, ‖fderiv ℝ (fun w => φ w) z‖ ^ 2 := by
  rw [← integral_add (test_mass_integrable φ) (test_gradient_integrable φ), hOneTest_norm]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    dsimp only
    rw [complex_dual_norm_sq]
    ring

def cutTest (p : ℂ) (r : ℝ) (φ : PlaneTest) : PlaneTest :=
  if h : 0 < r ∧ r < 1 then mulTestCLM (logCutoff p r) (contDiff_logCutoff h.1 h.2) φ else 0

theorem cutTest_apply (p : ℂ) {r : ℝ} (hr : 0 < r ∧ r < 1) (φ : PlaneTest) (z : ℂ) :
    cutTest p r φ z = φ z * logCutoff p r z := by
  simp only [cutTest, dif_pos hr, mulTestCLM_apply]

theorem cutTest_away (p : ℂ) {r : ℝ} (hr : 0 < r ∧ r < 1) (φ : PlaneTest) :
    p ∉ tsupport (φ - cutTest p r φ : PlaneTest) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [Metric.ball_mem_nhds p hr.1] with z hz
  change φ z - cutTest p r φ z = 0
  rw [cutTest_apply p hr, logCutoff_eq_one hr.1 hr.2 (by
    exact (show ‖z - p‖ < r by simpa only [Metric.mem_ball, dist_eq_norm] using hz).le), mul_one, sub_self]

theorem ground_le_four (z : ℂ) : ground z ≤ 4 := by
  unfold ground
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg ‖z‖]

theorem cutTest_tendsto (p : ℂ) (φ : PlaneTest) :
    Tendsto (fun r => hOneTest (cutTest p r φ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hCp : 0 ≤ C := (norm_nonneg (φ 0)).trans (hC 0)
  have hmass : Tendsto (fun r => ∫ z, ground z * cutTest p r φ z ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun r => 4 * C ^ 2 * ∫ z, logCutoff p r z ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_sq_cutoff p).const_mul (4 * C ^ 2)
    refine squeeze_zero' (Eventually.of_forall fun r => integral_nonneg
      (fun z => mul_nonneg (ground_pos z).le (sq_nonneg _))) ?_ hlim
    filter_upwards [small_radii] with r hr
    rw [← integral_const_mul]
    apply integral_mono (test_mass_integrable _) ((integrable_sq
      (contDiff_logCutoff hr.1 hr.2) (compact_logCutoff hr.1 hr.2)).const_mul _)
    intro z
    change ground z * cutTest p r φ z ^ 2 ≤ 4 * C ^ 2 * logCutoff p r z ^ 2
    rw [cutTest_apply p hr]
    have hsq : φ z ^ 2 ≤ C ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using (sq_le_sq₀ (norm_nonneg (φ z)) hCp).mpr (hC z)
    have h1 := mul_le_mul_of_nonneg_left hsq (ground_pos z).le
    have h2 := mul_le_mul_of_nonneg_right (ground_le_four z) (sq_nonneg C)
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg (logCutoff p r z))
    simpa only [mul_pow, mul_assoc] using h3
  have hgrad : Tendsto (fun r => ∫ z, ‖fderiv ℝ (fun w => cutTest p r φ w) z‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    apply (tendsto_prod φ.contDiff φ.hasCompactSupport p).congr'
    filter_upwards [small_radii] with r hr
    have he : (fun w => cutTest p r φ w) = fun w => φ w * logCutoff p r w :=
      funext (cutTest_apply p hr φ)
    rw [he]
  have hnorm : Tendsto (fun r => ‖hOneTest (cutTest p r φ)‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [hOneTest_norm_energy]
    simpa only [add_zero] using hmass.add hgrad
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hnorm
  convert hh using 1
  · funext r
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  · rw [Real.sqrt_zero]

theorem hOneTest_sub (φ ψ : PlaneTest) : hOneTest (φ - ψ) = hOneTest φ - hOneTest ψ := by
  simp only [← hOneTestCLM_apply, map_sub]

theorem hOne_eq_off_point (H K : HMinusOne) (p : ℂ)
    (he : ∀ φ : PlaneTest, p ∉ tsupport φ → H (hOneTest φ) = K (hOneTest φ)) : H = K := by
  have hall (φ : PlaneTest) : H (hOneTest φ) = K (hOneTest φ) := by
    have ht : Tendsto (fun r => (H - K) (hOneTest (cutTest p r φ))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [map_zero, Function.comp_apply] using! (H - K).continuous.continuousAt.tendsto.comp (cutTest_tendsto p φ)
    have heq : (fun r => (H - K) (hOneTest (cutTest p r φ))) =ᶠ[𝓝[>] 0]
        fun _ => (H - K) (hOneTest φ) := by
      filter_upwards [small_radii] with r hr
      have hh := he (φ - cutTest p r φ) (cutTest_away p hr φ)
      rw [hOneTest_sub, map_sub, map_sub] at hh
      change H _ - K _ = H _ - K _
      linarith
    have hz : (H - K) (hOneTest φ) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds (ht.congr' heq)
    exact sub_eq_zero.mp hz
  apply scalarPlane_injective
  ext φ
  rw [scalarPlane_spec, scalarPlane_spec]
  exact hall _

theorem scalar_eq_off_point (H K : HMinusOne) (p : ℂ)
    (he : ∀ φ : PlaneTest, p ∉ tsupport φ → scalarPlane H φ = scalarPlane K φ) : H = K := by
  apply hOne_eq_off_point H K p
  intro φ hφ
  let ψ := mulTestCLM ground ground_smooth φ
  have hψ : p ∉ tsupport ψ := fun h => hφ (tsupport_mul_subset_left h)
  have hdiv : dividedTest ψ = φ := by
    ext z
    rw [dividedTest_apply]
    change φ z * ground z / ground z = φ z
    exact mul_div_cancel_right₀ _ (ne_of_gt (ground_pos z))
  have hh := he ψ hψ
  rw [scalarPlane_spec, scalarPlane_spec, hdiv] at hh
  exact hh


end CriticalFK.P49

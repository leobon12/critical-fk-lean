import CriticalFK.P48SphereRegular
import CriticalFK.P48TestTransport

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

theorem sphereMassLp_difference_norm_sq {g h : Sphere → ℝ}
    (hg : Continuous g) (hh : Continuous h) :
    ‖sphereMassLp g - sphereMassLp h‖ ^ 2 = ∫ z, ground z * (g (pt z) - h (pt z)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (sphereMassLp g) (sphereMassLp h),
    sphereMassLp_coe hg, sphereMassLp_coe hh] with z hs hg' hh'
  rw [hs]
  simp only [Pi.sub_apply, hg', hh', real_inner_self_eq_norm_sq]
  have he : sphereMassJet g z - sphereMassJet h z = sphereMassJet (g - h) z := by
    ext i
    fin_cases i <;> simp [sphereMassJet, PiLp.sub_apply, mul_sub]
  rw [he, sphereMassJet_norm_sq]
  rfl

theorem sphereRegular_tendsto {g : ℕ → Sphere → ℝ} {h : Sphere → ℝ}
    (hg : ∀ n, Continuous (g n)) (hh : Continuous h)
    (ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (h x)))
    (A : ℝ) (hA : 0 ≤ A) (hb : ∀ n x, |g n x| ≤ A) (hc : ∀ x, |h x| ≤ A) :
    Tendsto (fun n => sphereRegular (g n)) atTop (𝓝 (sphereRegular h)) := by
  have hlim : Tendsto (fun n => ‖sphereMassLp (g n) - sphereMassLp h‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [sphereMassLp_difference_norm_sq (hg _) hh]
    have hpt (z : ℂ) : Tendsto (fun n => ground z * (g n (pt z) - h (pt z)) ^ 2)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ground z)).mul
        (((ht (pt z)).sub (tendsto_const_nhds (x := h (pt z)))).pow 2)
    have hbound (n : ℕ) (z : ℂ) : ‖ground z * (g n (pt z) - h (pt z)) ^ 2‖ ≤
        (2 * A) ^ 2 * ground z := by
      rw [Real.norm_of_nonneg (mul_nonneg (ground_pos z).le (sq_nonneg _))]
      have hs : |g n (pt z) - h (pt z)| ≤ 2 * A :=
        (abs_sub _ _).trans (by linarith [hb n (pt z), hc (pt z)])
      have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * A)).mpr hs
      rw [sq_abs] at hsq
      nlinarith [mul_le_mul_of_nonneg_left hsq (ground_pos z).le]
    simpa only [integral_zero, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Function.comp_apply, pt] using
      tendsto_integral_of_dominated_convergence
      (fun z => (2 * A) ^ 2 * ground z)
      (fun n => (ground_continuous.mul ((((hg n).comp OnePoint.continuous_coe).sub
        (hh.comp OnePoint.continuous_coe)).pow 2)).aestronglyMeasurable)
      (integrable_ground.const_mul ((2 * A) ^ 2))
      (fun n => ae_of_all _ (hbound n)) (ae_of_all _ hpt)
  have hLp : Tendsto (fun n => sphereMassLp (g n)) atTop (𝓝 (sphereMassLp h)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
    change Tendsto (fun n => Real.sqrt (‖sphereMassLp (g n) - sphereMassLp h‖ ^ 2))
      atTop (𝓝 (Real.sqrt 0)) at hs
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs
  simp_rw [sphereRegular_eq (hg _), sphereRegular_eq hh]
  have hc : Continuous (fun v : JetSpace => (innerSL ℝ v).comp hOneSubmodule.subtypeL) := by fun_prop
  exact hc.tendsto _ |>.comp hLp

theorem scalarPullback_regular (f : Sphere ≃ₜ Sphere) (hf : SmoothPositiveDiffeomorphism f)
    {r : Sphere → ℝ} (hr : Continuous r) :
    scalarPullback f (sphereRegular r) = sphereRegular (r ∘ f) := by
  apply hOne_clm_ext
  intro φ
  rw [← sphereHOne_sphereTest]
  change sphereRegular r (testTransport f (sphereHOne (sphereTest φ))) = _
  rw [testTransport_spec f hf _ (sphereTest_smooth φ), sphereRegular_apply hr
    (smooth_test_transport f hf (sphereTest_smooth φ)),
    sphereRegular_apply (hr.comp f.continuous) (sphereTest_smooth φ)]
  simp_rw [mul_assoc (ground _) (r _) (_ * _)]
  rw [round_change_variables f hf false false
    (fun z => r (pt z) * (sphereTest φ (f.symm (pt z)) * roundJacobian f.symm (pt z)))]
  apply integral_congr_ae
  filter_upwards [chartDomain_ae f false false] with z hz
  have he : pt (chartRead f false false z) = f (pt z) := chartPoint_coordinate false hz
  simp only [he, f.symm_apply_apply, Function.comp_apply, chartPoint, Bool.false_eq_true, ite_false]
  have hJ := roundJacobian_inverse f hf.1 hf.2.1 (pt z)
  linear_combination ground z * r (f (pt z)) * sphereTest φ (pt z) * hJ

end CriticalFK.P48

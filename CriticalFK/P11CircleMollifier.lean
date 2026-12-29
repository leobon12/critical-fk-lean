import CriticalFK.P11CircleProbe
import LQGMetric.Field.CircleAvgCont

noncomputable section
open Set MeasureTheory Filter Topology Metric QuantumZipper IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P11
open LQGMetric (TestC bumpTest)
open LQGMetric.CircleAvg

theorem test_density_probability (φ : TestC) (hφ0 : ∀ z, 0 ≤ φ z)
    (hφ1 : ∫ z, φ z = 1) : IsProbabilityMeasure (weight volume φ) := by
  have hi : Integrable (fun z => φ z) volume := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  constructor
  rw [weight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hφ0), hφ1, ENNReal.ofReal_one]

theorem test_density_convolution (φ : TestC) (hφ0 : ∀ z, 0 ≤ φ z)
    (hφ1 : ∫ z, φ z = 1) (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    μ ∗ (weight volume φ) = weight volume (fun w => ∫ v, φ (w-v) ∂μ) := by
  let ν := weight volume (φ)
  let : IsProbabilityMeasure ν := test_density_probability φ hφ0 hφ1
  let b := fun u : ℂ=>ENNReal.ofReal (φ u)
  have hb : Measurable b := φ.contDiff.continuous.measurable.ennreal_ofReal
  obtain ⟨M,hM⟩ := (show IsCompact (tsupport (φ)) from φ.hasCompactSupport).exists_bound_of_continuousOn φ.contDiff.continuous.continuousOn
  have hi (w : ℂ) : Integrable (fun v=>φ (w-v)) μ := by
    apply Integrable.of_bound (φ.contDiff.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable (max M 0)
    apply ae_of_all
    intro v
    change ‖φ (w-v)‖ ≤ max M 0
    by_cases h : w-v∈tsupport (φ)
    · exact (hM _ h).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport h,norm_zero]
      exact le_max_right _ _
  have hden (w : ℂ) : (∫⁻ v,b (w-v)∂μ)=ENNReal.ofReal ((fun w => ∫ v, φ (w-v) ∂μ) w) :=
    (ofReal_integral_eq_lintegral_ofReal (hi w) (ae_of_all _ (fun v=>hφ0 (w-v)))).symm
  ext A hA
  let f : ℂ→ℝ≥0∞ := A.indicator 1
  have hf : Measurable f := measurable_const.indicator hA
  have hg : Measurable (fun (p : ℂ × ℂ) =>b (p.2-p.1)*f p.2) :=
    (hb.comp (measurable_snd.sub measurable_fst)).mul (hf.comp measurable_snd)
  calc
    (μ ∗ ν) A = ∫⁻ w,f w∂(μ ∗ ν) := (lintegral_indicator_one hA).symm
    _ = ∫⁻ v,∫⁻ u,f (v+u)∂ν ∂μ := Measure.lintegral_conv hf
    _ = ∫⁻ v,∫⁻ u,b u*f (v+u)∂volume ∂μ := by
      apply lintegral_congr
      intro v
      exact lintegral_withDensity_eq_lintegral_mul volume hb (hf.comp (measurable_const.add measurable_id))
    _ = ∫⁻ v,∫⁻ w,b (w-v)*f w∂volume ∂μ := by
      apply lintegral_congr
      intro v
      have he := lintegral_add_right_eq_self (μ:=volume) (fun w : ℂ=>b (w-v)*f w) v
      simpa [add_comm v,Function.comp_def] using he
    _ = ∫⁻ w,∫⁻ v,b (w-v)*f w∂μ ∂volume := lintegral_lintegral_swap hg.aemeasurable
    _ = ∫⁻ w,ENNReal.ofReal ((fun w => ∫ v, φ (w-v) ∂μ) w)*f w∂volume := by
      apply lintegral_congr
      intro w
      rw [lintegral_mul_const (μ:=μ) (f:=fun v : ℂ=>b (w-v)) (f w) (hb.comp (measurable_const.sub measurable_id)),hden]
    _ = ∫⁻ w,f w∂weight volume ((fun w => ∫ v, φ (w-v) ∂μ)) :=
      (lintegral_withDensity_eq_lintegral_mul volume (QuantumZipper.K3.contDiff_integral_comp_sub μ continuous_id 0 φ.contDiff φ.hasCompactSupport).continuous.measurable.ennreal_ofReal hf).symm
    _ = _ := lintegral_indicator_one hA

theorem bump_density_probability (n : ℕ) :
    IsProbabilityMeasure (weight volume (bumpTest n 0)) :=
  test_density_probability _ (fun z => (bumpAt n 0).nonneg_normed z) (integral_bumpTest' n 0)

theorem circle_bump_nonneg (n : ℕ) (z : ℂ) (r : ℝ) (w : ℂ) : 0 ≤ circBump n z r w := by
  rw [circBump_apply, Real.circleAverage_def, smul_eq_mul]
  apply mul_nonneg (by positivity)
  exact intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
    (bumpAt n (circleMap z r θ)).nonneg_normed w

theorem circle_bump_law (n : ℕ) (z : ℂ) (r : ℝ) :
    ((weight volume (bumpTest n 0)).prod (circleUnif 0 1)).map
      (fun p : ℂ × ℂ => z + p.1 + r • p.2) = weight volume (circBump n z r) := by
  have := bump_density_probability n
  have h := test_density_convolution (bumpTest n 0)
    (fun z => (bumpAt n 0).nonneg_normed z) (integral_bumpTest' n 0) (circleUnif z r)
  have he : (fun w => ∫ v, bumpTest n 0 (w - v) ∂circleUnif z r) =
      (circBump n z r : ℂ → ℝ) := by
    funext w
    rw [circBump_apply, CoordReg.integral_circleUnif_eq_circleAverage
      (g := fun v => bumpTest n 0 (w - v)) (by fun_prop)]
    congr 1
    funext v
    exact (bumpTest_eq_sub n v w).symm
  rw [he, Measure.conv_comm, Measure.conv,
    ← Lib.N76_1SourceMixture.circle_map z r] at h
  have hm : Measurable (fun v : ℂ => z + r • v) := by fun_prop
  have hprod := Measure.map_prod_map (weight volume (bumpTest n 0)) (circleUnif 0 1)
    measurable_id hm
  rw [Measure.map_id] at hprod
  rw [hprod, Measure.map_map
    (show Measurable (fun p : ℂ × ℂ => p.1 + p.2) from measurable_fst.add measurable_snd)
    (measurable_id.prodMap hm)] at h
  convert h using 1
  congr 1
  funext p
  change z + p.1 + r • p.2 = p.1 + (z + r • p.2)
  abel

theorem density_map_of_pairing {U V : Window} (φ : Test V) (ψ : Test U)
    (hφ0 : ∀ z, 0 ≤ φ z) (hψ0 : ∀ z, 0 ≤ ψ z) (hφ1 : ∫ z, φ z = 1)
    {F : ℂ → ℂ} (hF : Measurable F)
    (hp : ∀ a : ℂ → ℝ, ∫ z, a z * ψ z = ∫ z, a (F z) * φ z) :
    (weight volume φ).map F = weight volume ψ := by
  let φ' : TestC := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
  let ψ' : TestC := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, subset_univ _⟩
  have hψ1 : ∫ z, ψ z = 1 := by
    have h := hp (fun _ => 1)
    simpa only [one_mul, hφ1] using h
  have : IsProbabilityMeasure (weight volume φ) := test_density_probability φ' hφ0 hφ1
  have : IsProbabilityMeasure (weight volume ψ) := test_density_probability ψ' hψ0 hψ1
  have : IsProbabilityMeasure ((weight volume φ).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  ext B hB
  let f : ℂ → ℝ := B.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hB
  have he (P : Measure ℂ) : ∫ z, f z ∂P = (P B).toReal := by
    rw [show f = B.indicator (fun _ => 1) from rfl, integral_indicator hB,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
  rw [← he ((weight volume φ).map F), ← he (weight volume ψ),
    integral_map hF.aemeasurable hf.aestronglyMeasurable]
  rw [weight, weight,
    GoodSample.integral_withDensity_ofReal φ.continuous.measurable hφ0,
    GoodSample.integral_withDensity_ofReal ψ.continuous.measurable hψ0]
  simpa only [mul_comm] using (hp f).symm

end CriticalFK.P11

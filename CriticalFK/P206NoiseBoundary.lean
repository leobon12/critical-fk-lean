import CriticalFK.P206GaussianBoundary
import IGBlueprint.Lib.N30_5FinMkCov

/-! Zero boundary traces of the Gaussian noise on a smaller domain.
The containing chart is fixed before taking the almost-sure event. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P206
open S10 Lib LQGMetric P205 N79_1Cmn IGBlueprint.QMarkov

theorem gaussian_zero_sq_lintegral {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X μ) {v : ℝ}
    (hv : 0 ≤ v) (hlaw : μ.map X = gaussianReal 0 v.toNNReal) :
    (∫⁻ x, ENNReal.ofReal (X x ^ 2) ∂μ) = ENNReal.ofReal v := by
  have heq := lintegral_map' (g := X) (f := fun y : ℝ => ENNReal.ofReal (y ^ 2))
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).aemeasurable hX
  rw [← heq, hlaw]
  have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v.toNNReal) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  have he := variance_of_integral_eq_zero (μ := gaussianReal 0 v.toNNReal)
    measurable_id.aemeasurable (integral_id_gaussianReal (μ := 0) (v := v.toNNReal))
  simp only [id_eq] at he
  rw [← he]
  change ENNReal.ofReal (Var[fun x : ℝ => x; gaussianReal 0 v.toNNReal]) = _
  rw [variance_fun_id_gaussianReal, Real.coe_toNNReal _ hv]

theorem gaussian_noise_sleeve_trace {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → PlaneField} (hX : AEMeasurable X μ)
    {A W : Window} (hAW : A ≤ W) {d : ℂ → ℂ} (hc : Chart W d)
    (hlaw : ∀ φ : PlaneTest, μ.map (fun x => X x φ) =
      gaussianReal 0 (greenCov (points A) φ φ).toNNReal)
    {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => X x
      (asTest ⊤ (pull W d (sleeveDensity n ψ)))) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hψ.2.1.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
  have hb : ∀ t, |ψ t| ≤ max M 0 := by
    intro t
    by_cases ht : t ∈ tsupport ψ
    · exact (hM t ht).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]
      exact le_max_right _ _
  let T : ℕ → PlaneTest := fun n => asTest ⊤ (pull W d (sleeveDensity n ψ))
  apply N25_5BankDyadic.ae_tendsto_zero_of_geometric_sq
    (fun n => (measurable_distOn_apply (T n)).comp_aemeasurable hX)
    (C := ENNReal.ofReal (256 * (max M 0) ^ 2 * Real.pi ^ 2 /
      (∫ t, sleeveBump t) ^ 2)) ENNReal.ofReal_ne_top
  filter_upwards [sleeve_cov_le hc (le_max_right _ _) hb,
    sleeve_good_tests hc hψ] with n hn hgood
  have hT : ⇑(T n) = pull W d (sleeveDensity n ψ) :=
    asTest_coe hgood.1 hgood.2.1 (hgood.2.2.trans le_top)
  let χ : Test W := asTest W (pull W d (sleeveDensity n ψ))
  have hχ : ⇑χ = pull W d (sleeveDensity n ψ) :=
    asTest_coe hgood.1 hgood.2.1 hgood.2.2
  have hcov := N30_5FinMkCov.green_mono hc.adm hAW (T n)
  rw [gaussian_zero_sq_lintegral
    ((measurable_distOn_apply (T n)).comp_aemeasurable hX) hcov.1 (hlaw (T n))]
  have hbound : greenCov (points A) (T n) (T n) ≤
      (256 * (max M 0) ^ 2 * Real.pi ^ 2 / (∫ t, sleeveBump t) ^ 2) *
        (1 / 2) ^ n := by
    apply hcov.2.trans
    have h := hn χ hχ
    change greenCov (points W) (T n) (T n) ≤ _
    change greenCov (points W) χ χ ≤ _ at h
    simpa only [hT, hχ] using h
  apply (ENNReal.ofReal_le_ofReal hbound).trans_eq
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
  congr 2
  rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem gaussian_noise_transported_trace {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → PlaneField} (hX : AEMeasurable X μ)
    {f : SphereMap} {V : Region} (hf : Extended f disc V)
    {A W : Window} (hW : points W = flat V) (hWa : ZBAdmissible W) (hAW : A ≤ W)
    (hlaw : ∀ φ : PlaneTest, μ.map (fun x => X x φ) =
      gaussianReal 0 (greenCov (points A) φ φ).toNNReal)
    (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => X x
      (transportedSleeve ⊤ f θ n ψ)) atTop (𝓝 0) := by
  have hc := chart_of_full_domain hf hW hWa
  have h := gaussian_noise_sleeve_trace hX hAW (chart_rotate hc (-θ)) hlaw hψ
  simpa only [pull_rotate hc.diff, transported_as_pull hf hW] using h

end CriticalFK.P206

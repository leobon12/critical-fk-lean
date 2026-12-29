import CriticalFK.P205Bump
import IGBlueprint.Lib.N79_1CmnFld

/-! P206: summable Gaussian variances for the actual dyadic sleeves. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped Real ENNReal ContDiff
namespace CriticalFK.P206
open S10 P205 IGBlueprint.Lib.N79_1Cmn IGBlueprint.QMarkov LQGMetric QuantumZipper

theorem sleeveWidth_eq (k : ℕ) : sleeveWidth k = (1 / 4 : ℝ) * (1 / 2) ^ k := by
  unfold sleeveWidth
  rw [zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast]
  simp
  ring

theorem sleeveBump_le_one (t : ℝ) : sleeveBump t ≤ 1 := by
  rw [bump_eq]
  exact (mul_le_mul (glue_le_one _) (glue_le_one _)
    (expNegInvGlue.nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem sleeveDensity_le (k : ℕ) {ψ : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ t, |ψ t| ≤ M) (z : ℂ) :
    |sleeveDensity k ψ z| ≤ 2 * M / (sleeveWidth k * ∫ t, sleeveBump t) := by
  by_cases hz : 1 - 2 * sleeveWidth k < ‖z‖ ∧ ‖z‖ < 1 - sleeveWidth k
  · have hn : 1 / 2 ≤ ‖z‖ := by linarith [width_le k, hz.1]
    have hd : 0 < sleeveWidth k * ‖z‖ * ∫ t, sleeveBump t :=
      mul_pos (mul_pos (width_pos k) (by linarith)) bump_integral_pos
    unfold sleeveDensity
    rw [abs_div, abs_mul, abs_of_nonneg (bump_nonneg _), abs_of_pos hd]
    refine (div_le_div_of_nonneg_right
      ((mul_le_mul (sleeveBump_le_one _) (hb _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul M)) hd.le).trans ?_
    rw [div_le_div_iff₀ hd (mul_pos (width_pos k) bump_integral_pos)]
    have := mul_le_mul_of_nonneg_left hn
      (mul_nonneg hM (mul_nonneg (width_pos k).le bump_integral_pos.le))
    nlinarith
  · rw [density_zero hz, abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) hM)
      (mul_nonneg (width_pos k).le bump_integral_pos.le)

theorem sleeveDensity_off_rim (k : ℕ) (ψ : ℝ → ℝ) :
    ∀ z ∉ rim (4 * sleeveWidth k), sleeveDensity k ψ z = 0 := by
  intro z hz
  apply density_zero
  intro ⟨h1, h2⟩
  apply hz
  refine ⟨?_, by linarith [width_pos k]⟩
  have he : 1 + 4 * sleeveWidth k ≤ Real.exp (4 * sleeveWidth k) := by
    linarith [Real.add_one_le_exp (4 * sleeveWidth k)]
  have hε := width_pos k
  have hε1 := width_le k
  have hi : (1 + 4 * sleeveWidth k)⁻¹ ≤ 1 - 2 * sleeveWidth k := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  rw [Real.exp_neg]
  exact ((inv_anti₀ (by positivity) he).trans hi).trans_lt h1

theorem sleeve_rim_image {W : Window} {d : ℂ → ℂ} (hc : Chart W d) :
    ∀ᶠ k in atTop, rim (4 * sleeveWidth k) ⊆ d '' points W := by
  obtain ⟨r, -, hr, hi⟩ := hc.ring
  have ht : Tendsto (fun k => Real.exp (-(4 * sleeveWidth k))) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto _).comp (width_tendsto.const_mul 4).neg
    simpa only [Function.comp_def, mul_zero, neg_zero, Real.exp_zero] using h
  filter_upwards [ht.eventually (lt_mem_nhds hr)] with k hk z hz
  exact hi ⟨hk.trans hz.1, hz.2⟩

theorem sleeve_image {W : Window} {d : ℂ → ℂ} (hc : Chart W d) :
    ∀ᶠ k in atTop, sleeve k ⊆ d '' points W := by
  obtain ⟨r, -, hr, hi⟩ := hc.ring
  have ht : Tendsto (fun k => 1 - 2 * sleeveWidth k) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (width_tendsto.const_mul 2)
  filter_upwards [ht.eventually (lt_mem_nhds hr)] with k hk z hz
  exact hi ⟨hk.trans_le hz.1, by linarith [hz.2, width_pos k]⟩

theorem sleeve_good_tests {W : Window} {d : ℂ → ℂ} (hc : Chart W d)
    {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∀ᶠ k in atTop,
      ContDiff ℝ ∞ (pull W d (sleeveDensity k ψ)) ∧
      HasCompactSupport (pull W d (sleeveDensity k ψ)) ∧
      tsupport (pull W d (sleeveDensity k ψ)) ⊆ points W := by
  filter_upwards [sleeve_image hc] with k hk
  obtain ⟨h1, h2, h3⟩ := pull_test hc.diff hc.inj (density_smooth k hψ)
    (sleeve_compact k) (fun z hz => density_off hz) hk
  exact ⟨h1, h2, h3.trans (back_sub hk)⟩

/-- The bound is uniform in the sleeve index and decays geometrically. -/
theorem sleeve_cov_le {W : Window} {d : ℂ → ℂ} (hc : Chart W d)
    {ψ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hb : ∀ t, |ψ t| ≤ M) :
    ∀ᶠ k in atTop, ∀ χ : Test W, ⇑χ = pull W d (sleeveDensity k ψ) →
      zeroGFFTestCov W χ χ ≤
        (256 * M ^ 2 * Real.pi ^ 2 / (∫ t, sleeveBump t) ^ 2) * (1 / 2) ^ k := by
  filter_upwards [sleeve_rim_image hc] with k hk χ hχ
  refine (cov_rim hc (mul_pos (by norm_num) (width_pos k)) hk
    (div_nonneg (mul_nonneg (by norm_num) hM)
      (mul_nonneg (width_pos k).le bump_integral_pos.le))
    (sleeveDensity_off_rim k ψ) (sleeveDensity_le k hM hb) hχ).trans_eq ?_
  have hε := (width_pos k).ne'
  have hI := bump_integral_pos.ne'
  calc _ = 1024 * M ^ 2 * Real.pi ^ 2 * sleeveWidth k / (∫ t, sleeveBump t) ^ 2 := by
        field_simp
        <;> ring
    _ = _ := by rw [sleeveWidth_eq]; ring

/-- A zero-Dirichlet Gaussian field sees zero in every fixed angular sleeve.
The smooth mean is subtracted before taking the boundary limit. -/
theorem gaussian_sleeve_trace {W : Window} {d : ℂ → ℂ} (hc : Chart W d)
    {c : ℂ → ℝ} (hcl : LocallyIntegrableOn c (points W))
    {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∀ᵐ h ∂gffLaw W c,
      Tendsto (fun k => h (asTest W (pull W d (sleeveDensity k ψ))) -
        ∫ z, c z * pull W d (sleeveDensity k ψ) z) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hψ.2.1.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
  have hb : ∀ t, |ψ t| ≤ max M 0 := by
    intro t
    by_cases ht : t ∈ tsupport ψ
    · exact (hM t ht).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]
      exact le_max_right _ _
  obtain ⟨hP, -, hX⟩ := Lib.N25_2.gff_gffLaw hc.adm hcl
  let T : ℕ → Test W := fun k => asTest W (pull W d (sleeveDensity k ψ))
  have key : ∀ᵐ h ∂gffLaw W c,
      Tendsto (fun k => h (T k) - ∫ z, c z * T k z) atTop (𝓝 0) := by
    refine Lib.N25_5BankDyadic.ae_tendsto_zero_of_geometric_sq
      (fun k => (hX.measurable (T k)).aemeasurable)
      (C := ENNReal.ofReal (256 * (max M 0) ^ 2 * Real.pi ^ 2 /
        (∫ t, sleeveBump t) ^ 2)) ENNReal.ofReal_ne_top ?_
    filter_upwards [sleeve_cov_le hc (le_max_right _ _) hb, sleeve_good_tests hc hψ]
      with k h1 h2
    have e : ⇑(T k) = pull W d (sleeveDensity k ψ) := asTest_coe h2.1 h2.2.1 h2.2.2
    have hm := hX.measurable (T k)
    have hL : MemLp (fun h : Fld W => id h (T k) - ∫ z, c z * T k z) 2
        (gffLaw W c) := (hX.gaussian.hasGaussianLaw_eval (T k)).memLp_two
    have hv : ∫ h, (id h (T k) - ∫ z, c z * T k z) ^ 2 ∂gffLaw W c =
        zeroGFFTestCov W (T k) (T k) := by
      rw [← variance_of_integral_eq_zero hm.aemeasurable (hX.centered (T k)),
        ← covariance_self hm.aemeasurable]
      exact hX.covariance_eq (T k) (T k)
    calc _ = ENNReal.ofReal (∫ h, (id h (T k) - ∫ z, c z * T k z) ^ 2 ∂gffLaw W c) :=
          (ofReal_integral_eq_lintegral_ofReal hL.integrable_sq
            (Eventually.of_forall fun _ => sq_nonneg _)).symm
      _ ≤ ENNReal.ofReal ((256 * (max M 0) ^ 2 * Real.pi ^ 2 /
          (∫ t, sleeveBump t) ^ 2) * (1 / 2) ^ k) := by
          rw [hv]; exact ENNReal.ofReal_le_ofReal (h1 (T k) e)
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
          congr 2
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  filter_upwards [key] with h hh
  refine hh.congr' ?_
  filter_upwards [sleeve_good_tests hc hψ] with k hk
  rw [show ⇑(T k) = pull W d (sleeveDensity k ψ) from asTest_coe hk.1 hk.2.1 hk.2.2]

end CriticalFK.P206

import CriticalFK.P202Energy
import InteractingSLE.Spec.Sobolev.Duality

/-! P202: the Fourier transform of a normalized test decays like the third power, uniformly in the test; the value of
a distribution on a small test is bounded by an average of its values on localized trigonometric functions. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric LQGMetric
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace

namespace CriticalFK.P202
open S10 InteractingSLE.Sobolev

theorem norm_iter_cplx {φ : ℂ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (k : ℕ) (x : ℂ) :
    ‖iteratedFDeriv ℝ k (cplx φ) x‖ = ‖iteratedFDeriv ℝ k φ x‖ :=
  LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI (hφ.contDiffAt (x := x)) (by exact_mod_cast le_top)

theorem integral_iter_le {φ : PlaneTest} (hφ : NormalizedTest φ) {k : ℕ} (hk : k < 4) :
    ∫ v, ‖iteratedFDeriv ℝ k (cplx φ) v‖ ≤ Real.pi := by
  have h0 : ∀ v ∉ closedBall (0 : ℂ) 1, ‖iteratedFDeriv ℝ k (cplx φ) v‖ = 0 := fun v hv => by
    rw [norm_iter_cplx φ.contDiff, norm_eq_zero]
    by_contra h
    exact hv (hφ.1 (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) k (subset_tsupport _ h)))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have h1 : ∀ v ∈ closedBall (0 : ℂ) 1, ‖‖iteratedFDeriv ℝ k (cplx φ) v‖‖ ≤ 1 := fun v _ => by
    rw [norm_norm, norm_iter_cplx φ.contDiff]
    exact (hφ.2 v).2 k (Finset.mem_range.2 hk)
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℂ))
    (isCompact_closedBall (0 : ℂ) 1).measure_lt_top h1
  refine (le_abs_self _).trans (h2.trans (le_of_eq ?_))
  rw [one_mul, measureReal_def, Complex.volume_closedBall]
  simp

theorem integrable_iter (φ : PlaneTest) (k n : ℕ) :
    Integrable fun v : ℂ => ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (cplx φ) v‖ := by
  have h1 : Continuous fun v : ℂ => ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (cplx φ) v‖ :=
    (continuous_norm.pow k).mul (((contDiff_cplx φ.contDiff).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm)
  exact h1.integrable_of_hasCompactSupport
    (((hasCompactSupport_cplx φ.hasCompactSupport).iteratedFDeriv n).norm.mul_left)

/-- **Decay of the Fourier transform**, uniform in the test. -/
theorem fourier_decay {φ : PlaneTest} (hφ : NormalizedTest φ) (w : ℂ) :
    ‖𝓕 (cplx φ) w‖ ≤ 132 * Real.pi * (1 + ‖w‖) ^ (-3 : ℝ) := by
  have hb : ∀ n : ℕ, n ≤ 3 → ‖w‖ ^ n * ‖𝓕 (cplx φ) w‖ ≤ 2 ^ n * ((n : ℝ) + 1) * Real.pi := fun n hn => by
    have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (f := cplx φ) (K := 0) (N := 3)
      ((contDiff_cplx φ.contDiff).of_le (by exact_mod_cast le_top)) (fun k n _ _ => integrable_iter φ k n)
      (k := 0) (n := n) le_rfl (by exact_mod_cast hn) w
    simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add] at h
    refine h.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.sum_le_card_nsmul _ _ Real.pi fun p hp => ?_).trans (le_of_eq ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      have h1' : p.1 = 0 := by simpa using h1
      have h2' : p.2 < 4 := lt_of_lt_of_le (Finset.mem_range.1 h2) (by omega)
      rw [h1']
      simp only [pow_zero, one_mul]
      exact integral_iter_le hφ h2'
    · simp
  have h0 := hb 0 (by norm_num)
  have h3 := hb 3 le_rfl
  norm_num at h0 h3
  have hp : 0 < (1 + ‖w‖) ^ (3 : ℕ) := by positivity
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ hp]
  have h4 : (1 + ‖w‖) ^ 3 ≤ 4 * (1 + ‖w‖ ^ 3) := by
    nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - 1), mul_nonneg (norm_nonneg w) (sq_nonneg (‖w‖ - 1))]
  have hF := norm_nonneg (𝓕 (cplx φ) w)
  calc ‖𝓕 (cplx φ) w‖ * (1 + ‖w‖) ^ 3 ≤ ‖𝓕 (cplx φ) w‖ * (4 * (1 + ‖w‖ ^ 3)) := mul_le_mul_of_nonneg_left h4 hF
    _ = 4 * ‖𝓕 (cplx φ) w‖ + 4 * (‖w‖ ^ 3 * ‖𝓕 (cplx φ) w‖) := by ring
    _ ≤ 132 * Real.pi := by linarith

/-- Scaling and translation. -/
theorem fourier_scaled (φ : ℂ → ℝ) (z : ℂ) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) :
    ‖𝓕 (cplx fun w => φ ((w - z) / (δ : ℂ))) ξ‖ = δ ^ 2 * ‖𝓕 (cplx φ) (δ • ξ)‖ := by
  let g : ℂ → ℂ := fun w => 𝐞 (-⟪w, ξ⟫) • cplx φ ((w - z) / (δ : ℂ))
  have e1 : 𝓕 (cplx fun w => φ ((w - z) / (δ : ℂ))) ξ = ∫ w, g w := by rw [Real.fourier_eq]; rfl
  have e2 : ∫ w, g w = ∫ w, g (w + z) := (integral_add_right_eq_self g z).symm
  have e3 := Measure.integral_comp_smul (volume : Measure ℂ) (fun w => g (w + z)) δ
  have hfr : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have e4 : ∀ u : ℂ, g (δ • u + z) = ((𝐞 (-⟪z, ξ⟫) : Circle) : ℂ) * (𝐞 (-⟪u, δ • ξ⟫) • cplx φ u) := fun u => by
    show 𝐞 (-⟪δ • u + z, ξ⟫) • cplx φ ((δ • u + z - z) / (δ : ℂ)) = _
    have h1 : (δ • u + z - z) / (δ : ℂ) = u := by
      rw [add_sub_cancel_right, Complex.real_smul, mul_div_cancel_left₀]
      exact_mod_cast hδ.ne'
    rw [h1, ← smul_eq_mul, ← Circle.smul_def, smul_smul, ← AddChar.map_add_eq_mul]
    congr 2
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_right]; ring
  simp only [e4] at e3
  rw [integral_const_mul, hfr] at e3
  have e5 : ∫ u, 𝐞 (-⟪u, δ • ξ⟫) • cplx φ u = 𝓕 (cplx φ) (δ • ξ) := by rw [Real.fourier_eq]
  rw [e5] at e3
  have e6 := congrArg norm e3
  rw [norm_mul, Circle.norm_coe, one_mul, norm_smul, Real.norm_eq_abs, abs_abs, abs_of_pos (by positivity)] at e6
  rw [e1, e2, e6]
  field_simp

/-- The averaging measure at scale `ρ`. -/
def wm (ρ : ℝ) : Measure ℂ := volume.withDensity fun ξ => ENNReal.ofReal (ρ ^ 2 * (1 + ρ * ‖ξ‖) ^ (-3 : ℝ))

theorem measurable_wm (ρ : ℝ) : Measurable fun ξ : ℂ => ENNReal.ofReal (ρ ^ 2 * (1 + ρ * ‖ξ‖) ^ (-3 : ℝ)) := by
  fun_prop

/-- The total mass does not depend on the scale. -/
theorem wm_univ {ρ : ℝ} (hρ : 0 < ρ) : wm ρ univ = wm 1 univ := by
  have hfr : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hi : Integrable fun ξ : ℂ => (1 + ‖ξ‖) ^ (-3 : ℝ) := integrable_one_add_norm (by rw [hfr]; norm_num)
  have key : ∀ {σ : ℝ}, 0 < σ → wm σ univ = ENNReal.ofReal (∫ ξ : ℂ, (1 + ‖ξ‖) ^ (-3 : ℝ)) := fun {σ} hσ => by
    have e : ∀ ξ : ℂ, (1 + σ * ‖ξ‖) ^ (-3 : ℝ) = (1 + ‖σ • ξ‖) ^ (-3 : ℝ) := fun ξ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
    have hi2 : Integrable fun ξ : ℂ => σ ^ 2 * (1 + σ * ‖ξ‖) ^ (-3 : ℝ) := by
      simp only [e]
      exact (hi.comp_smul hσ.ne').const_mul _
    rw [wm, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun ξ => by positivity), integral_const_mul]
    congr 1
    simp only [e]
    rw [Measure.integral_comp_smul (volume : Measure ℂ) (fun ξ : ℂ => (1 + ‖ξ‖) ^ (-3 : ℝ)) σ, hfr,
      abs_of_pos (by positivity), smul_eq_mul]
    field_simp
  rw [key hρ, key one_pos]

theorem wm_one_lt_top : wm 1 univ < ⊤ := by
  have hfr : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  rw [wm, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := finite_integral_one_add_norm (E := ℂ) (μ := volume) (r := 3) (by rw [hfr]; norm_num)
  simpa using h

/-- Hölder for a finite measure. -/
theorem lintegral_rpow_le {α : Type} [MeasurableSpace α] (μ : Measure α) {G : α → ℝ≥0∞} (hG : AEMeasurable G μ) {p : ℝ}
    (hp : 1 < p) : (∫⁻ x, G x ∂μ) ^ p ≤ μ univ ^ (p - 1) * ∫⁻ x, G x ^ p ∂μ := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := one_pos.trans hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hG (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one] at h
  have h2 := ENNReal.rpow_le_rpow h hp0.le
  refine h2.trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one, mul_comm]
  congr 2
  have : p - 1 ≠ 0 := (sub_pos.2 hp).ne'
  field_simp

variable {U : Window}

/-- The `p`-th power average of a distribution over the localized trigonometric functions. -/
def avg (ρ : ℝ) (p : ℝ) (θ : Test U) (T : Fld U) : ℝ≥0∞ :=
  ∫⁻ ξ, (ENNReal.ofReal |T (cosTest θ ξ)| ^ p + ENNReal.ofReal |T (sinTest θ ξ)| ^ p) ∂wm ρ

theorem measurable_cos_abs (θ : Test U) (T : Fld U) : Measurable fun ξ => ENNReal.ofReal |T (cosTest θ ξ)| :=
  ENNReal.measurable_ofReal.comp (T.continuous.comp (continuous_cosTest θ)).abs.measurable

theorem measurable_sin_abs (θ : Test U) (T : Fld U) : Measurable fun ξ => ENNReal.ofReal |T (sinTest θ ξ)| :=
  ENNReal.measurable_ofReal.comp (T.continuous.comp (continuous_sinTest θ)).abs.measurable

/-- The value on a product, as an average over the frequencies. -/
theorem apply_mul_le (T : Fld U) (θ : Test U) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) {ρ B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ ξ, ‖𝓕 (cplx ψ) ξ‖ ≤ B * (ρ ^ 2 * (1 + ρ * ‖ξ‖) ^ (-3 : ℝ))) :
    ENNReal.ofReal |T (mulTest θ hψ)| ≤ ENNReal.ofReal B *
      ∫⁻ ξ, (ENNReal.ofReal |T (cosTest θ ξ)| + ENNReal.ofReal |T (sinTest θ ξ)|) ∂wm ρ := by
  have hc : ∀ ξ, |fourierCos ψ ξ| ≤ ‖𝓕 (cplx ψ) ξ‖ := fun ξ => Complex.abs_re_le_norm _
  have hs : ∀ ξ, |fourierSin ψ ξ| ≤ ‖𝓕 (cplx ψ) ξ‖ := fun ξ => by
    unfold fourierSin; rw [abs_neg]; exact Complex.abs_im_le_norm _
  have key : ∀ (a c : ℂ → ℝ), (∀ ξ, |a ξ| ≤ ‖𝓕 (cplx ψ) ξ‖) →
      ENNReal.ofReal |∫ ξ, a ξ * c ξ| ≤ ENNReal.ofReal B * ∫⁻ ξ, ENNReal.ofReal
        (ρ ^ 2 * (1 + ρ * ‖ξ‖) ^ (-3 : ℝ)) * ENNReal.ofReal |c ξ| := fun a c ha => by
    rw [← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    rw [enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← mul_assoc, ← ENNReal.ofReal_mul hB]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((ha ξ).trans (hF ξ))) _
  rw [apply_mulTest_eq T θ hψ hψc]
  refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine (add_le_add (key _ _ hc) (key _ _ hs)).trans (le_of_eq ?_)
  have hwd : ∫⁻ ξ, (ENNReal.ofReal |T (cosTest θ ξ)| + ENNReal.ofReal |T (sinTest θ ξ)|) ∂wm ρ =
      ∫⁻ ξ, ENNReal.ofReal (ρ ^ 2 * (1 + ρ * ‖ξ‖) ^ (-3 : ℝ)) *
        (ENNReal.ofReal |T (cosTest θ ξ)| + ENNReal.ofReal |T (sinTest θ ξ)|) :=
    lintegral_withDensity_eq_lintegral_mul volume (measurable_wm ρ)
      (g := fun ξ => ENNReal.ofReal |T (cosTest θ ξ)| + ENNReal.ofReal |T (sinTest θ ξ)|)
      ((measurable_cos_abs θ T).add (measurable_sin_abs θ T))
  have hadd := lintegral_add_left (μ := (volume : Measure ℂ))
    (f := fun ξ => ENNReal.ofReal (ρ ^ 2 * (1 + ρ * ‖ξ‖) ^ (-3 : ℝ)) * ENNReal.ofReal |T (cosTest θ ξ)|)
    ((measurable_wm ρ).mul (measurable_cos_abs θ T))
    (fun ξ => ENNReal.ofReal (ρ ^ 2 * (1 + ρ * ‖ξ‖) ^ (-3 : ℝ)) * ENNReal.ofReal |T (sinTest θ ξ)|)
  rw [hwd, ← mul_add, ← hadd]
  congr 1
  refine lintegral_congr fun ξ => ?_
  rw [mul_add]

/-- **The deterministic estimate**: a small normalized test on which the cutoff `θ` is one. -/
theorem scaled_le {p : ℝ} (hp : 1 < p) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {U : Window} (T : Fld U) (θ : Test U) (φ : PlaneTest),
    NormalizedTest φ → ∀ (z : ℂ) (δ ρ : ℝ), 0 < δ → δ ≤ ρ → ρ ≤ 2 * δ → closedBall z δ ⊆ points U →
      (∀ w ∈ closedBall z δ, θ w = 1) →
        ENNReal.ofReal |T (scaledTest U φ z δ)| ^ p ≤ C * avg ρ p θ T := by
  set B : ℝ := 8 * (132 * Real.pi) with hBdef
  have hB : 0 ≤ B := by positivity
  have hp0 : 0 < p := one_pos.trans hp
  have hM : wm 1 univ ^ (p - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) wm_one_lt_top.ne
  refine ⟨ENNReal.ofReal B ^ p * (wm 1 univ ^ (p - 1) * 2 ^ (p - 1)), ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top hM
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)), ?_⟩
  intro U T θ φ hφ z δ ρ hδ hδρ hρδ hBU hθ
  have hρ : 0 < ρ := hδ.trans_le hδρ
  let ψ : ℂ → ℝ := fun w => φ ((w - z) / (δ : ℂ))
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ :=
    φ.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hψ0 : Function.support ψ ⊆ closedBall z δ := fun w hw => by
    have h1 := hφ.1 (subset_tsupport _ (hw : φ ((w - z) / (δ : ℂ)) ≠ 0))
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, div_le_one hδ] at h1
    rwa [mem_closedBall, dist_eq_norm]
  have hts : tsupport ψ ⊆ closedBall z δ := closure_minimal hψ0 isClosed_closedBall
  have hψc : HasCompactSupport ψ := (isCompact_closedBall z δ).of_isClosed_subset (isClosed_tsupport _) hts
  have e1 : scaledTest U φ z δ = mulTest θ hψ := by
    refine DFunLike.coe_injective ?_
    funext w
    have h1 : scaledTest U φ z δ w = ψ w := by
      have hex : ∃ χ : Test U, ∀ w, χ w = ψ w := ⟨⟨ψ, hψ, hψc, hts.trans hBU⟩, fun _ => rfl⟩
      exact Classical.epsilon_spec (p := fun χ : Test U => ∀ w, χ w = ψ w) hex w
    rw [h1, mulTest_apply]
    by_cases hw : w ∈ closedBall z δ
    · rw [hθ w hw, one_mul]
    · rw [Function.notMem_support.1 fun h => hw (hψ0 h), mul_zero]
  have hF : ∀ ξ, ‖𝓕 (cplx ψ) ξ‖ ≤ B * (ρ ^ 2 * (1 + ρ * ‖ξ‖) ^ (-3 : ℝ)) := fun ξ => by
    have h1 : ‖𝓕 (cplx ψ) ξ‖ = δ ^ 2 * ‖𝓕 (cplx φ) (δ • ξ)‖ := fourier_scaled φ z hδ ξ
    have h2 := fourier_decay hφ (δ • ξ)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ] at h2
    have h3 : (1 + δ * ‖ξ‖) ^ (-3 : ℝ) ≤ 8 * (1 + ρ * ‖ξ‖) ^ (-3 : ℝ) := by
      have h4 : (1 + ρ * ‖ξ‖) / 2 ≤ 1 + δ * ‖ξ‖ := by nlinarith [norm_nonneg ξ]
      have h5 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 + ρ * ‖ξ‖) / 2) h4 (by norm_num : (-3 : ℝ) ≤ 0)
      rw [Real.div_rpow (by positivity) zero_le_two] at h5
      refine h5.trans (le_of_eq ?_)
      rw [show (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]; norm_num]
      field_simp
    have h6 : δ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hδ.le hδρ 2
    rw [h1]
    calc δ ^ 2 * ‖𝓕 (cplx φ) (δ • ξ)‖ ≤ ρ ^ 2 * (132 * Real.pi * (8 * (1 + ρ * ‖ξ‖) ^ (-3 : ℝ))) :=
          mul_le_mul h6 (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (norm_nonneg _) (sq_nonneg _)
      _ = _ := by rw [hBdef]; ring
  have hG : Measurable fun ξ => ENNReal.ofReal |T (cosTest θ ξ)| + ENNReal.ofReal |T (sinTest θ ξ)| :=
    (measurable_cos_abs θ T).add (measurable_sin_abs θ T)
  have h1 := ENNReal.rpow_le_rpow (apply_mul_le T θ hψ hψc hB hF) hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at h1
  have h2 := lintegral_rpow_le (wm ρ) hG.aemeasurable hp
  rw [wm_univ hρ] at h2
  have h3 : ∫⁻ ξ, (ENNReal.ofReal |T (cosTest θ ξ)| + ENNReal.ofReal |T (sinTest θ ξ)|) ^ p ∂wm ρ ≤
      2 ^ (p - 1) * avg ρ p θ T := by
    unfold avg
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)]
    exact lintegral_mono fun ξ => ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp.le
  rw [e1]
  calc _ ≤ _ := h1
    _ ≤ ENNReal.ofReal B ^ p * (wm 1 univ ^ (p - 1) * (2 ^ (p - 1) * avg ρ p θ T)) :=
        mul_le_mul_right (h2.trans (mul_le_mul_right h3 _)) _
    _ = _ := by ring

end CriticalFK.P202

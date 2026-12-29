import CriticalFK.P202Dirichlet
import InteractingSLE.Spec.Sobolev.GFFRegularity
import IGBlueprint.Lib.N22_1FinGreen
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-! P202: the variance of the free field on a test of size one carried by a ball of radius `r` is at most a constant
times `r ^ (2 (2 - η))`, uniformly up to the boundary of the domain (Sobolev embedding of the energy space). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric LQGMetric QuantumZipper
open scoped ENNReal NNReal

namespace CriticalFK.P202

theorem eLpNorm_two_le {E : Type} [NormedAddCommGroup E] {g : ℂ → E} (hg : Continuous g)
    (hi : Integrable fun x => ‖g x‖ ^ 2) {B : ℝ} (hB : ∫ x, ‖g x‖ ^ 2 ≤ B) :
    eLpNorm g 2 volume ≤ ENNReal.ofReal (Real.sqrt B) := by
  have hm : MemLp g 2 volume := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 hi
  rw [hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  exact Real.rpow_le_rpow (integral_nonneg fun x => sq_nonneg _) hB (by norm_num)

variable {U : Window}

theorem cut_point {f χ : ℂ → ℝ} (hfd : Differentiable ℝ f) (hχd : Differentiable ℝ χ) {S : Set ℂ} (hS : tsupport χ ⊆ S)
    (hχ1 : ∀ x, |χ x| ≤ 1) {M : ℝ} (hM : ∀ x, ‖fderiv ℝ χ x‖ ≤ M) (x : ℂ) :
    ‖fderiv ℝ (fun y => f y * χ y) x‖ ^ 2 ≤ 2 * ‖fderiv ℝ f x‖ ^ 2 + 2 * M ^ 2 * S.indicator (fun x => f x ^ 2) x := by
  have e : fderiv ℝ (fun y => f y * χ y) x = f x • fderiv ℝ χ x + χ x • fderiv ℝ f x := fderiv_fun_mul (hfd x) (hχd x)
  have h1 : ‖fderiv ℝ (fun y => f y * χ y) x‖ ≤ |f x| * ‖fderiv ℝ χ x‖ + ‖fderiv ℝ f x‖ := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [mul_le_of_le_one_left (norm_nonneg (fderiv ℝ f x)) (hχ1 x)]
  have h2 : (|f x| * ‖fderiv ℝ χ x‖) ^ 2 ≤ M ^ 2 * S.indicator (fun x => f x ^ 2) x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, mul_pow, sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM x) 2) (sq_nonneg _)
    · rw [indicator_of_notMem hx]
      have : fderiv ℝ χ x = 0 := by
        by_contra h
        exact hx (hS (support_fderiv_subset (𝕜 := ℝ) h))
      rw [this]; simp
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (|f x| * ‖fderiv ℝ χ x‖ - ‖fderiv ℝ f x‖)]

theorem integrable_grad {u : ℂ → ℝ} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (hc : HasCompactSupport u) :
    Integrable fun x => ‖fderiv ℝ u x‖ ^ 2 := by
  have h1 : Continuous fun x => ‖fderiv ℝ u x‖ ^ 2 := (hu.continuous_fderiv (by simp)).norm.pow 2
  have h2 : HasCompactSupport fun x => ‖fderiv ℝ u x‖ ^ 2 :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun t : ℂ →L[ℝ] ℝ => ‖t‖ ^ 2) (by simp)
  exact h1.integrable_of_hasCompactSupport h2

/-- The gradient of a cut function is controlled by the energy. -/
theorem cut_gradient (hA : Lib.N22_1Fin.Anch U) {R : ℝ} (χ : ℂ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : tsupport χ ⊆ closedBall 0 R) (hχ1 : ∀ x, |χ x| ≤ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f ∈ zeroSpace (U : Set ℂ), ∫ x, ‖fderiv ℝ (fun y => f y * χ y) x‖ ^ 2 ≤
      A * dirichletEnergyOn (U : Set ℂ) f := by
  have hcc : HasCompactSupport χ := (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport _) hχc
  obtain ⟨C, hC, hloc⟩ := hA.local_bound R
  obtain ⟨M, hM⟩ := (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hcc.fderiv (𝕜 := ℝ))
  refine ⟨2 * (2 * Real.pi) + 2 * M ^ 2 * C, by positivity, fun f hf => ?_⟩
  have i1 := InteractingSLE.Sobolev.integrable_sq_fderiv hf
  have i2 : Integrable ((closedBall (0 : ℂ) R).indicator fun x => f x ^ 2) :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).2
      ((hf.1.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 R))
  have h4 := integral_mono (integrable_grad (hf.1.mul hχ) hf.2.1.mul_right)
    ((i1.const_mul 2).add (i2.const_mul (2 * M ^ 2)))
    (cut_point (hf.1.differentiable (by simp)) (hχ.differentiable (by simp)) hχc hχ1 hM)
  have h5 : ∫ x, (2 * ‖fderiv ℝ f x‖ ^ 2 + 2 * M ^ 2 * (closedBall (0 : ℂ) R).indicator (fun x => f x ^ 2) x) =
      2 * (2 * Real.pi * dirichletEnergyOn (U : Set ℂ) f) + 2 * M ^ 2 * ∫ x in closedBall (0 : ℂ) R, f x ^ 2 := by
    rw [integral_add (i1.const_mul 2) (i2.const_mul (2 * M ^ 2)), integral_const_mul, integral_const_mul,
      InteractingSLE.Sobolev.integral_sq_fderiv_eq hf, integral_indicator isClosed_closedBall.measurableSet]
  have h6 : 2 * M ^ 2 * ∫ x in closedBall (0 : ℂ) R, f x ^ 2 ≤ 2 * M ^ 2 * (C * dirichletEnergyOn (U : Set ℂ) f) :=
    mul_le_mul_of_nonneg_left (hloc f hf) (by positivity)
  refine h4.trans ((le_of_eq h5).trans ?_)
  linarith

/-- The exponents. -/
theorem exponents {q : ℝ≥0} (hq : 2 ≤ q) : ∃ p : ℝ≥0, 1 ≤ p ∧ p < 2 ∧ (p : ℝ)⁻¹ - ((2 : ℕ) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ := by
  have hq0 : 0 < q := lt_of_lt_of_le two_pos hq
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpr : ((2 * q / (q + 2) : ℝ≥0) : ℝ) = 2 * q / (q + 2) := by push_cast; ring
  refine ⟨2 * q / (q + 2), ?_, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, hpr, NNReal.coe_one, le_div_iff₀ (by positivity)]; linarith
  · rw [← NNReal.coe_lt_coe, hpr, NNReal.coe_ofNat, div_lt_iff₀ (by positivity)]; linarith
  · rw [hpr]
    apply le_of_eq
    push_cast
    field_simp
    ring

/-- Hölder on a ball, for the norm of a gradient which vanishes off the ball. -/
theorem holder_ball {S : Set ℂ} {D : ℂ → ℂ →L[ℝ] ℝ} (hD : Continuous D) (h0 : ∀ x ∉ S, D x = 0) {p : ℝ≥0} (hp : p ≤ 2) :
    eLpNorm D p volume ≤ eLpNorm D 2 volume * volume S ^ (1 / (p : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) := by
  have h3 : eLpNorm (fun x => ‖D x‖) p (volume.restrict S) = eLpNorm (fun x => ‖D x‖) p volume := by
    refine eLpNorm_restrict_eq_of_support_subset fun x hx => ?_
    by_contra h
    exact hx (by simp [h0 x h])
  have h4 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (volume : Measure ℂ).restrict S) (f := fun x => ‖D x‖)
    (p := (p : ℝ≥0∞)) (q := 2) (by exact_mod_cast hp) hD.norm.aestronglyMeasurable
  rw [Measure.restrict_apply_univ, h3, eLpNorm_norm, eLpNorm_norm] at h4
  exact h4.trans (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)

/-- Gagliardo and Nirenberg for functions carried by a fixed ball, with the `L²` norm of the gradient. -/
theorem gns_ball (R : ℝ) {q : ℝ≥0} (hq : 2 ≤ q) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ u : ℂ → ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u → Function.support u ⊆ closedBall 0 R →
      eLpNorm u q volume ≤ K * eLpNorm (fderiv ℝ u) 2 volume := by
  obtain ⟨p, hp1, hp2, hexp⟩ := exponents hq
  have hfr : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  set S := closedBall (0 : ℂ) R with hS
  have hSv : volume S ≠ ⊤ := (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne
  set c := eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure ℂ) S p q
  have hex : 0 ≤ 1 / (p : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal := by
    rw [ENNReal.coe_toReal, ENNReal.toReal_ofNat, sub_nonneg]
    exact one_div_le_one_div_of_le (by exact_mod_cast lt_of_lt_of_le one_pos hp1) (by exact_mod_cast hp2.le)
  refine ⟨c * volume S ^ (1 / (p : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal),
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg hex hSv), fun u hus husup => ?_⟩
  have hDsup : ∀ x ∉ S, fderiv ℝ u x = 0 := fun x hx => by
    by_contra h
    exact hx (closure_minimal husup isClosed_closedBall (support_fderiv_subset (𝕜 := ℝ) h))
  have hDc : Continuous (fderiv ℝ u) := hus.continuous_fderiv (by simp)
  have h2 := eLpNorm_le_eLpNorm_fderiv_of_le (μ := (volume : Measure ℂ)) (F := ℝ) (hus.of_le (by simp)) husup hp1
    (by rw [hfr]; exact_mod_cast hp2) (by rw [hfr]; exact hexp) isBounded_closedBall
  have h4 := holder_ball hDc hDsup hp2.le
  refine h2.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right (h4.trans (le_of_eq (mul_comm _ _))) _

/-- **Sobolev embedding of the energy space on a ball.** -/
theorem exists_embedding (hA : Lib.N22_1Fin.Anch U) {R : ℝ} (hR : 0 < R) {q : ℝ≥0} (hq : 2 ≤ q) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f ∈ zeroSpace (U : Set ℂ), eLpNorm f q (volume.restrict (closedBall 0 R)) ≤
      K * ENNReal.ofReal (Real.sqrt (dirichletEnergyOn (U : Set ℂ) f)) := by
  let χ : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, by linarith⟩
  have hχc : tsupport (χ : ℂ → ℝ) ⊆ closedBall 0 (R + 1) := χ.tsupport_eq.le
  obtain ⟨A, hA0, hgr⟩ := cut_gradient hA (R := R + 1) χ χ.contDiff hχc fun x => by
    rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
  obtain ⟨K, hK, hgns⟩ := gns_ball (R + 1) hq
  refine ⟨K * ENNReal.ofReal (Real.sqrt A), ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top, fun f hf => ?_⟩
  have hus : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => f y * χ y := hf.1.mul χ.contDiff
  have h1 : eLpNorm f q (volume.restrict (closedBall 0 R)) ≤ eLpNorm (fun y => f y * χ y) q volume := by
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_mono_measure (fun y => f y * χ y) Measure.restrict_le_self)
    refine (ae_restrict_iff' isClosed_closedBall.measurableSet).2 (ae_of_all _ fun x hx => ?_)
    show f x = f x * χ x
    rw [χ.one_of_mem_closedBall hx, mul_one]
  have h2 := hgns _ hus fun x hx => hχc (subset_tsupport _ (right_ne_zero_of_mul hx))
  have h5 := eLpNorm_two_le (hus.continuous_fderiv (by simp)) (integrable_grad hus hf.2.1.mul_right) (hgr f hf)
  rw [Real.sqrt_mul hA0, ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at h5
  refine (h1.trans h2).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right h5 _

/-- **The variance of a small test.** -/
theorem exists_variance (hU : ZBAdmissible U) {R : ℝ} (hR : 0 < R) {q : ℝ≥0} (hq : 2 ≤ q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ψ : Test U) (z : ℂ) (r : ℝ), 0 < r → closedBall z r ⊆ closedBall 0 R → (∀ x, |ψ x| ≤ 1) →
      (∀ x ∉ closedBall z r, ψ x = 0) → greenCov (points U) ψ ψ ≤ (A * (r ^ 2) ^ (1 - (q : ℝ)⁻¹)) ^ 2 := by
  by_cases hne : (U : Set ℂ).Nonempty
  swap
  · refine ⟨0, le_rfl, fun ψ z r _ _ _ _ => ?_⟩
    refine InteractingSLE.Sobolev.zeroGFFTestCov_le_of_forall hU (sq_nonneg _) fun v hv => ?_
    have : v = 0 := by
      funext x
      by_contra h
      exact hne ⟨x, hv.2.2 (subset_tsupport _ h)⟩
    rw [this]; simp [dirichletEnergyOn]
  obtain ⟨K, hK, hemb⟩ := exists_embedding (Lib.N22_1Fin.anch_of_adm hU hne) hR hq
  have hq1 : 1 ≤ q := one_le_two.trans hq
  have hθ : 0 ≤ 1 - (q : ℝ)⁻¹ := by
    rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hq1)
  set L : ℝ := Real.pi ^ (1 - (q : ℝ)⁻¹) with hL
  refine ⟨K.toReal * L, by positivity, fun ψ z r hr hzR hψ1 hψ0 => ?_⟩
  refine InteractingSLE.Sobolev.zeroGFFTestCov_le_of_forall hU (sq_nonneg _) fun v hv => ?_
  set B := closedBall z r with hB
  have hBc : IsCompact B := isCompact_closedBall z r
  set s := Real.sqrt (dirichletEnergyOn (U : Set ℂ) v) with hs
  have hE0 : 0 ≤ dirichletEnergyOn (U : Set ℂ) v := by unfold dirichletEnergyOn; positivity
  have hvi : IntegrableOn (fun x => ‖v x‖) B := (hv.1.continuous.norm).continuousOn.integrableOn_compact hBc
  have h1 : |∫ x, v x * ψ x| ≤ ∫ x in B, ‖v x‖ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) (f := fun x => v x * ψ x)
      fun x hx => by rw [hψ0 x hx, mul_zero], ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hvi (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs (ψ x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hψ1 x)
  have h2 : ENNReal.ofReal (∫ x in B, ‖v x‖) = eLpNorm v 1 (volume.restrict B) := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    exact ofReal_integral_norm_eq_lintegral_enorm
      (hv.1.continuous.continuousOn.integrableOn_compact hBc)
  have h3 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (volume : Measure ℂ).restrict B) (f := v)
    (p := 1) (q := (q : ℝ≥0∞)) (by exact_mod_cast hq1) hv.1.continuous.aestronglyMeasurable
  have h4 : eLpNorm v q (volume.restrict B) ≤ K * ENNReal.ofReal s :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hzR le_rfl)).trans (hemb v hv)
  have h5 : volume B ^ (1 - (q : ℝ)⁻¹) = ENNReal.ofReal (L * (r ^ 2) ^ (1 - (q : ℝ)⁻¹)) := by
    rw [hB, Complex.volume_closedBall, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ,
      Real.mul_rpow (by positivity) Real.pi_pos.le, mul_comm]
  rw [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.coe_toReal, div_one, one_div, h5] at h3
  have h6 : ENNReal.ofReal (∫ x in B, ‖v x‖) ≤ ENNReal.ofReal (K.toReal * s * (L * (r ^ 2) ^ (1 - (q : ℝ)⁻¹))) := by
    rw [h2, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK]
    exact h3.trans (mul_le_mul_left h4 _)
  have h7 := h1.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h6)
  have h8 := pow_le_pow_left₀ (abs_nonneg _) h7 2
  rw [sq_abs] at h8
  refine h8.trans (le_of_eq ?_)
  rw [show dirichletEnergyOn (U : Set ℂ) v = s ^ 2 from (Real.sq_sqrt hE0).symm]
  ring

end CriticalFK.P202

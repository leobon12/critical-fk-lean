import CriticalFK.P1136Geo
import IGBlueprint.Lib.N21_2GaussianLimit
import IGBlueprint.Lib.N37_4FinTipMean

/-! P1136: at a fixed old record, the conditional law of the field given the
new side is Gaussian on ALL tests, with a mean which is a distribution. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open LQGMetric
open scoped Classical ENNReal
namespace CriticalFK.P1136
open IGBlueprint.Lib IGBlueprint.Lib.N37_4Fin

theorem bdd_adm {U : Window} (hU : S43.BoundedDisk U) : ZBAdmissible U :=
  LQGMetric.zbAdmissible_of_isBounded hU.2

theorem zbAdmissible_H : ZBAdmissible hWin := zbAdmissible_of_subset_H subset_rfl

theorem cov_smul {U A : Window} (hU : ZBAdmissible U) (hA : A ≤ U) (t : ℝ) (φ : Test U) :
    greenCov (points A) (t • φ : Test U) (t • φ : Test U) = t ^ 2 * greenCov (points A) φ φ := by
  rw [N26_1Fin.greenCov_eq hU hA, N26_1Fin.greenCov_eq hU hA, N26_1Fin.ambientRiesz_smul hU hA,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- Characters of a shifted variable with a normal law. -/
theorem chars_of_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {a v e : ℝ} (hv : 0 ≤ v)
    (h : P.map (fun x => X x - e) = gaussianReal a v.toNNReal) (t : ℝ) :
    ∫ x, cis (t * X x) ∂P = charGaussian (t * (a + e)) (t ^ 2 * v) := by
  have h1 := charFun_gaussianReal (μ := a) (v := v.toNNReal) t
  rw [← h, charFun_apply_real, integral_map (hX.sub_const _).aemeasurable (by fun_prop),
    Real.coe_toNNReal _ hv] at h1
  have h2 : ∀ x, cis (t * X x) = Complex.exp (t * ((X x - e : ℝ) : ℂ) * Complex.I) * cis (t * e) :=
    fun x => by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [h2]
  rw [integral_mul_const, h1]
  unfold cis charGaussian
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Gaussian values whose variances vanish converge almost surely along a subsequence. -/
theorem exists_subseq {U W : Window} (hU : ZBAdmissible U) (hW : W ≤ U) {K : Measure (Fld U)}
    [IsProbabilityMeasure K] {g : Fld U} (hK : Gau W K id g) {θ : ℕ → Test U}
    (hθ : Tendsto (fun n => greenCov (points W) (θ n) (θ n)) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ T ∂K, Tendsto (fun n => T (θ (k n)) - g (θ (k n))) atTop (𝓝 0) := by
  have h : TendstoInMeasure K (fun n (T : Fld U) => T (θ n) - g (θ n)) atTop fun _ => (0 : ℝ) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hb (n : ℕ) : K {T : Fld U | ε ≤ ‖T (θ n) - g (θ n) - 0‖} ≤
        ENNReal.ofReal (greenCov (points W) (θ n) (θ n) / ε ^ 2) := by
      have h1 := meas_ge_le_variance_div_sq (dev_memLp hU hW measurable_id hK (θ n)) hε
      rw [dev_var hU hW measurable_id hK, dev_mean hU hW measurable_id hK] at h1
      exact h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hb
    have h2 := ENNReal.tendsto_ofReal (hθ.div_const (ε ^ 2))
    rwa [zero_div, ENNReal.ofReal_zero] at h2
  exact h.exists_seq_tendsto_ae

variable {Y : Type} [MeasurableSpace Y] {U W : Window} {f : ℂ → ℂ}

/-- The characters of pushed tests. -/
theorem pushed_chars (hf : IsConformalBijection f (points hWin) (points W))
    {L : Measure (Fld U)} {g : Fld U} {V : Window} {g' : HField} {σ : ℝ}
    (hσ : σ ^ 2 = 1) (hV : V ≤ hWin) {b : HTest → ℝ} (hb : ∀ (t : ℝ) ψ, b (t • ψ) = t * b ψ)
    (h : ∀ ψ : HTest, ∫ T, cis (σ * (T (up U hf ψ) - g (up U hf ψ)) + b ψ) ∂L =
      charGaussian (g' ψ) (greenCov (points V) ψ ψ)) (ψ : HTest) (t : ℝ) :
    ∫ T, cis (t * T (up U hf ψ)) ∂L =
      charGaussian (t * (g (up U hf ψ) + σ * (g' ψ - b ψ))) (t ^ 2 * greenCov (points V) ψ ψ) := by
  have h1 := h ((t * σ) • ψ)
  have hc : greenCov (points V) ((t * σ) • ψ : HTest) ((t * σ) • ψ : HTest) =
      t ^ 2 * greenCov (points V) ψ ψ := by
    rw [cov_smul zbAdmissible_H hV, mul_pow, hσ, mul_one]
  rw [hc, map_smul, smul_eq_mul] at h1
  have h2 : ∀ T : Fld U, cis (t * T (up U hf ψ)) =
      cis (σ * (T (up U hf ((t * σ) • ψ)) - g (up U hf ((t * σ) • ψ))) + b ((t * σ) • ψ)) *
        cis (t * (g (up U hf ψ) - σ * b ψ)) := fun T => by
    rw [up_smul, map_smul, map_smul, hb, smul_eq_mul, smul_eq_mul]
    unfold cis; rw [← Complex.exp_add]; congr 1
    rw [← add_mul, ← Complex.ofReal_add]; congr 2
    linear_combination (-(t * (T (up U hf ψ) - g (up U hf ψ)))) * hσ
  simp_rw [h2]
  rw [integral_mul_const, h1]
  unfold cis charGaussian
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- **The full conditional law at a fixed old record.** -/
theorem fixed_record (hU : S43.BoundedDisk U) (hW : W ≤ U)
    (hf : IsConformalBijection f (points hWin) (points W)) {K : Measure (Fld U)}
    [IsProbabilityMeasure K] {g : Fld U} (hK : Gau W K id g) {ρ : Measure Y}
    {L : Y → Measure (Fld U)} [∀ y, IsProbabilityMeasure (L y)] {V : Y → Window} {g' : Y → HField}
    {σ : ℝ} (hσ : σ ^ 2 = 1) {b : HTest → ℝ} (hb : ∀ (t : ℝ) ψ, b (t • ψ) = t * b ψ)
    (hs : ∀ S, MeasurableSet S → (∀ᵐ T ∂K, T ∈ S) → ∀ᵐ y ∂ρ, ∀ᵐ T ∂L y, T ∈ S)
    (hN : ∀ᵐ y ∂ρ, V y ≤ hWin ∧ ∀ ψ : HTest,
      ∫ T, cis (σ * (T (up U hf ψ) - g (up U hf ψ)) + b ψ) ∂L y =
        charGaussian (g' y ψ) (greenCov (points (V y)) ψ ψ)) :
    ∀ᵐ y ∂ρ, ∃ M : Fld U, Gau (img f (V y)) (L y) id M ∧
      ∀ ψ : HTest, M (up U hf ψ) = g (up U hf ψ) + σ * (g' y ψ - b ψ) := by
  have hu := bdd_adm hU
  have hj : ∀ j, ∀ᵐ y ∂ρ, ∃ c : ℝ, ∀ t : ℝ, ∫ T, cis (t * T (distGen U j)) ∂L y =
      charGaussian (t * c) (t ^ 2 * greenCov (points (img f (V y))) (distGen U j) (distGen U j)) := by
    intro j
    set φ := distGen U j
    obtain ⟨φn, h1, h2⟩ := exists_cut hU hW φ
    obtain ⟨k, hk, hlim⟩ := exists_subseq hu hW hK (h2 W le_rfl).1
    have me (θ : Test U) : Measurable fun T : Fld U => T θ - g θ :=
      (measurable_distOn_apply θ).sub_const _
    have hS := hs _ (measurableSet_tendsto_fun (fun n => me (φn (k n) - φ)) measurable_const) hlim
    filter_upwards [hS, hN] with y h3 h4
    have hVi : img f (V y) ≤ W := img_le hf _
    choose ψ hψ hψs using fun n => exists_up hW hf (φn (k n)) (h1 _)
    have hcov (n : ℕ) : greenCov (points (img f (V y))) (φn (k n)) (φn (k n)) =
        greenCov (points (V y)) (ψ n) (ψ n) := by
      have hvH : points (V y) ⊆ H := h4.1
      rw [points_img hf, inter_eq_left.2 hvH, ← hψ n]
      exact cov_up hW hf (V y).isOpen hvH _
    have hv (n : ℕ) : 0 ≤ greenCov (points (img f (V y))) (φn (k n)) (φn (k n)) :=
      N26_1Fin.greenCov_nonneg hu (hVi.trans hW) _
    have hv0 : 0 ≤ greenCov (points (img f (V y))) φ φ :=
      N26_1Fin.greenCov_nonneg hu (hVi.trans hW) _
    let a (n : ℕ) : ℝ := σ * (g' y (ψ n) - b (ψ n))
    have hG (n : ℕ) : (L y).map (fun T => T (φn (k n)) - g (φn (k n))) = gaussianReal (a n)
        (greenCov (points (img f (V y))) (φn (k n)) (φn (k n))).toNNReal := by
      refine N42_1Fin.law_of_char (me _).aemeasurable (hv n) fun t => ?_
      have h5 := pushed_chars hf hσ h4.1 hb h4.2 (ψ n) t
      rw [hψ n, ← hcov n] at h5
      have h6 : ∀ T : Fld U, cis (t * (T (φn (k n)) - g (φn (k n)))) =
          cis (t * T (φn (k n))) * cis (-(t * g (φn (k n)))) := fun T => by
        unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
      simp_rw [h6]
      rw [integral_mul_const, h5]
      unfold cis charGaussian
      rw [← Complex.exp_add]; congr 1; simp only [a]; push_cast; ring
    obtain ⟨c, hc⟩ := N21_2.gaussian_limit_ae (P := L y) (fun n => me (φn (k n))) (me φ) hv hv0 hG
      ((h2 _ hVi).2.comp hk.tendsto_atTop) (by
        filter_upwards [h3] with T hT
        have h7 : Tendsto (fun n => (T (φn (k n) - φ) - g (φn (k n) - φ)) + (T φ - g φ)) atTop
          (𝓝 (0 + (T φ - g φ))) := (show Tendsto _ _ _ from hT).add_const _
        rw [zero_add] at h7
        refine h7.congr fun n => ?_
        rw [map_sub, map_sub]; ring)
    exact ⟨c + g φ, chars_of_law (measurable_distOn_apply φ) hv0 hc⟩
  filter_upwards [ae_all_iff.2 hj, hN] with y h1 h2
  have hVi : img f (V y) ≤ U := (img_le hf _).trans hW
  obtain ⟨M, hM⟩ := exists_mean_dist hu hVi h1
  refine ⟨M, hM, fun ψ => ?_⟩
  obtain ⟨h3, h4⟩ := mean_of_char (P := L y) (measurable_distOn_apply (up U hf ψ)).aemeasurable
    (N26_1Fin.greenCov_nonneg zbAdmissible_H h2.1 ψ) (pushed_chars hf hσ h2.1 hb h2.2 ψ)
  have h5 := dev_mean hu hVi measurable_id hM (up U hf ψ)
  unfold dev at h5
  simp only [id] at h5
  rw [integral_sub h3 (integrable_const _), integral_const, probReal_univ, one_smul, h4] at h5
  linarith

end CriticalFK.P1136

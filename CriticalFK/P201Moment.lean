import CriticalFK.P201GreenC
import IGBlueprint.Lib.N27_1FinCond
import IGBlueprint.Lib.N29_7TerminalLimit

/-! P201: laws of fields which are given by Gaussian characters: moments, and independence of a
limit variable from a restricted field, read from the characters. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N27_1Fin (cis_cont norm_cis_one)
open scoped ENNReal NNReal

namespace CriticalFK.P201

theorem meas_ev {U : Window} (φ : Test U) : Measurable fun T : Fld U => T φ :=
  LQGMetric.measurable_distOn_apply φ

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_eq (x : ℝ) : cis x = (Real.cos x : ℂ) + Real.sin x * Complex.I := by
  unfold cis; rw [Complex.exp_mul_I]; push_cast; rfl

theorem norm_cis_sub_le (a b : ℝ) : ‖cis a - cis b‖ ≤ |a - b| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
  have e : cis a - cis b = cis b * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    unfold cis; rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, norm_cis_one, one_mul]
  simpa using h

theorem charG_add (a b v w : ℝ) :
    charGaussian (a + b) (v + w) = charGaussian a v * charGaussian b w := by
  unfold charGaussian; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem charG_cont : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
  unfold charGaussian; fun_prop

theorem norm_charG {a v : ℝ} (hv : 0 ≤ v) : ‖charGaussian a v‖ ≤ 1 := by
  unfold charGaussian
  rw [Complex.norm_exp]
  refine Real.exp_le_one_iff.2 ?_
  simp; linarith

/-- A variable with Gaussian characters is Gaussian. -/
theorem second_moment {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]
    {X : Ω → ℝ} (hX : Measurable X) {a v : ℝ} (hv : 0 ≤ v)
    (h : ∀ t : ℝ, ∫ ω, cis (t * X ω) ∂κ = charGaussian (t * a) (t ^ 2 * v)) :
    MemLp X 2 κ ∧ ∫ ω, X ω ^ 2 ∂κ = v + a ^ 2 := by
  have : IsProbabilityMeasure (κ.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have e : κ.map X = gaussianReal a v.toNNReal := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply_real, charFun_gaussianReal, integral_map hX.aemeasurable (by fun_prop)]
    have h1 := h t
    unfold cis charGaussian at h1
    simp only [Complex.ofReal_mul] at h1
    rw [h1]; congr 1
    rw [Real.coe_toNNReal v hv]; push_cast; ring
  have hg : HasLaw X (gaussianReal a v.toNNReal) κ := ⟨hX.aemeasurable, e⟩
  have hL : MemLp X 2 κ := by
    have := memLp_id_gaussianReal (μ := a) (v := v.toNNReal) 2
    rw [← e] at this
    exact (memLp_map_measure_iff (by fun_prop) hX.aemeasurable).1 this
  refine ⟨hL, ?_⟩
  have h1 : Var[X; κ] = v := by
    rw [hg.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal v hv]
  have h2 : κ[X] = a := by rw [hg.integral_eq, integral_id_gaussianReal]
  have h3 := variance_eq_sub hL
  rw [h1, h2] at h3
  have : ∫ ω, X ω ^ 2 ∂κ = κ[X ^ 2] := rfl
  rw [this]; linarith

/-- **Independence from characters.** If `cis X` factorizes against all characters of the field `r`,
then it factorizes against all bounded functions of `r`. -/
theorem factor_all {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]
    {V : Window} {X : Ω → ℝ} (hX : Measurable X) {r : Ω → Fld V} (hr : Measurable r) {ρ : ℂ}
    (h : ∀ ψ : Test V, ∫ ω, cis (X ω) * cis (r ω ψ) ∂κ = ρ * ∫ ω, cis (r ω ψ) ∂κ)
    {Φ : Fld V → ℂ} (hΦ : Measurable Φ) (hb : ∀ g, ‖Φ g‖ ≤ 1) :
    ∫ ω, cis (X ω) * Φ (r ω) ∂κ = ρ * ∫ ω, Φ (r ω) ∂κ := by
  have mc : ∀ ψ : Test V, Measurable fun ω => cis (r ω ψ) := fun ψ =>
    cis_cont.measurable.comp ((meas_ev ψ).comp hr)
  have conj_cis : ∀ x, (starRingEnd ℂ) (cis x) = cis (-x) := fun x => by
    unfold cis; rw [← Complex.exp_conj]; congr 1; simp
  have h' : ∀ ψ : Test V, ∫ ω, cis (-X ω) * cis (r ω ψ) ∂κ = (starRingEnd ℂ) ρ * ∫ ω, cis (r ω ψ) ∂κ := by
    intro ψ
    have h1 := congrArg (starRingEnd ℂ) (h (-ψ))
    rw [map_mul, ← integral_conj, ← integral_conj] at h1
    simpa only [map_mul, conj_cis, map_neg, neg_neg] using h1
  -- positive weights
  have key : ∀ (f : ℝ → ℝ) (c : ℝ), Measurable f → (∀ x, |f x| ≤ 1) →
      (∀ ψ : Test V, ∫ ω, (f (X ω) : ℂ) * cis (r ω ψ) ∂κ = (c : ℂ) * ∫ ω, cis (r ω ψ) ∂κ) →
      ∫ ω, (f (X ω) : ℂ) * Φ (r ω) ∂κ = (c : ℂ) * ∫ ω, Φ (r ω) ∂κ := by
    intro f c hf hf1 H
    have w0 : ∀ x, 0 ≤ 1 + f x := fun x => by linarith [(abs_le.1 (hf1 x)).1]
    have w2 : ∀ x, 1 + f x ≤ 2 := fun x => by linarith [(abs_le.1 (hf1 x)).2]
    have hc0 : 0 ≤ 1 + c := by
      have h1 := H 0
      simp only [map_zero, cis_zero, mul_one, integral_const, probReal_univ, one_smul] at h1
      have h2 : ∫ ω, f (X ω) ∂κ = c := by
        have : ((∫ ω, f (X ω) ∂κ : ℝ) : ℂ) = c := by rw [← h1]; exact (integral_ofReal).symm
        exact_mod_cast this
      have h3 : ∫ ω, (-1 : ℝ) ∂κ ≤ ∫ ω, f (X ω) ∂κ :=
        integral_mono (integrable_const _) (Integrable.of_bound (hf.comp hX).aestronglyMeasurable 1
          (ae_of_all _ fun ω => hf1 _)) fun ω => (abs_le.1 (hf1 (X ω))).1
      simp at h3; linarith
    have mw : Measurable fun ω => ENNReal.ofReal (1 + f (X ω)) :=
      (measurable_const.add (hf.comp hX)).ennreal_ofReal
    set κ' := κ.withDensity fun ω => ENNReal.ofReal (1 + f (X ω)) with hκ'
    have hfin : IsFiniteMeasure κ' := by
      refine isFiniteMeasure_withDensity ?_
      refine ((lintegral_mono fun p => ENNReal.ofReal_le_ofReal (w2 _)).trans_lt ?_).ne
      rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    have calc1 : ∀ g : Fld V → ℂ, Measurable g → (∀ T, ‖g T‖ ≤ 1) →
        ∫ T, g T ∂κ'.map r = ∫ ω, g (r ω) ∂κ + ∫ ω, (f (X ω) : ℂ) * g (r ω) ∂κ := by
      intro g hg hg1
      rw [integral_map hr.aemeasurable hg.aestronglyMeasurable, hκ',
        integral_withDensity_eq_integral_toReal_smul mw (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
        ← integral_add]
      · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        show (ENNReal.ofReal (1 + f (X ω))).toReal • g (r ω) = _
        rw [ENNReal.toReal_ofReal (w0 _), Complex.real_smul]; push_cast; ring
      · exact Integrable.of_bound (hg.comp hr).aestronglyMeasurable 1 (ae_of_all _ fun _ => hg1 _)
      · refine Integrable.of_bound ((Complex.measurable_ofReal.comp (hf.comp hX)).mul
          (hg.comp hr)).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
        rw [norm_mul, Complex.norm_real]
        exact mul_le_one₀ (hf1 _) (norm_nonneg _) (hg1 _)
    have L : κ'.map r = ENNReal.ofReal (1 + c) • κ.map r := by
      have : IsFiniteMeasure (ENNReal.ofReal (1 + c) • κ.map r) := by
        constructor
        rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
      refine Lib.N22_1.fld_measure_eq_of_char fun ψ => ?_
      rw [calc1 (fun T => cis (T ψ)) (cis_cont.measurable.comp (meas_ev ψ)) fun T => (norm_cis_one _).le,
        integral_smul_measure, integral_map (f := fun T : Fld V => cis (T ψ)) hr.aemeasurable
          (cis_cont.measurable.comp (meas_ev ψ)).aestronglyMeasurable, H ψ,
        ENNReal.toReal_ofReal hc0, Complex.real_smul]
      push_cast; ring
    have e1 := calc1 Φ hΦ hb
    rw [L, integral_smul_measure, integral_map hr.aemeasurable hΦ.aestronglyMeasurable,
      ENNReal.toReal_ofReal hc0, Complex.real_smul] at e1
    push_cast at e1
    linear_combination -e1
  have bcis : ∀ (s : ℝ) (g : Fld V → ℂ), Measurable g → (∀ T, ‖g T‖ ≤ 1) →
      Integrable (fun ω => cis (s * X ω) * g (r ω)) κ := fun s g hg hg1 =>
    Integrable.of_bound ((cis_cont.measurable.comp (hX.const_mul s)).mul (hg.comp hr)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [norm_mul, norm_cis_one, one_mul]; exact hg1 _)
  have hcos : ∀ ψ : Test V, ∫ ω, (Real.cos (X ω) : ℂ) * cis (r ω ψ) ∂κ = (ρ.re : ℂ) * ∫ ω, cis (r ω ψ) ∂κ := by
    intro ψ
    have mψ : Measurable fun T : Fld V => cis (T ψ) := cis_cont.measurable.comp (meas_ev ψ)
    have i1 := bcis 1 _ mψ fun T => (norm_cis_one _).le
    have i2 := bcis (-1) _ mψ fun T => (norm_cis_one _).le
    simp only [one_mul, neg_one_mul] at i1 i2
    have e : ∀ ω, (Real.cos (X ω) : ℂ) * cis (r ω ψ) =
        (1 / 2 : ℂ) * (cis (X ω) * cis (r ω ψ) + cis (-X ω) * cis (r ω ψ)) := fun ω => by
      rw [cis_eq (X ω), cis_eq (-X ω), Real.cos_neg, Real.sin_neg]; push_cast; ring
    simp_rw [e]
    rw [integral_const_mul, integral_add i1 i2, h ψ, h' ψ, Complex.re_eq_add_conj]; ring
  have hsin : ∀ ψ : Test V, ∫ ω, (Real.sin (X ω) : ℂ) * cis (r ω ψ) ∂κ = (ρ.im : ℂ) * ∫ ω, cis (r ω ψ) ∂κ := by
    intro ψ
    have mψ : Measurable fun T : Fld V => cis (T ψ) := cis_cont.measurable.comp (meas_ev ψ)
    have i1 := bcis 1 _ mψ fun T => (norm_cis_one _).le
    have i2 := bcis (-1) _ mψ fun T => (norm_cis_one _).le
    simp only [one_mul, neg_one_mul] at i1 i2
    have e : ∀ ω, (Real.sin (X ω) : ℂ) * cis (r ω ψ) =
        (1 / (2 * Complex.I) : ℂ) * (cis (X ω) * cis (r ω ψ) - cis (-X ω) * cis (r ω ψ)) := fun ω => by
      rw [cis_eq (X ω), cis_eq (-X ω), Real.cos_neg, Real.sin_neg]; push_cast
      field_simp; ring
    simp_rw [e]
    rw [integral_const_mul, integral_sub i1 i2, h ψ, h' ψ, Complex.im_eq_sub_conj]; ring
  have a1 := key Real.cos ρ.re Real.measurable_cos (fun x => Real.abs_cos_le_one x) hcos
  have a2 := key Real.sin ρ.im Real.measurable_sin (fun x => Real.abs_sin_le_one x) hsin
  have b1 : ∀ f : ℝ → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      Integrable (fun ω => (f (X ω) : ℂ) * Φ (r ω)) κ := fun f hf hf1 =>
    Integrable.of_bound ((Complex.measurable_ofReal.comp (hf.comp hX)).mul
      (hΦ.comp hr)).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        rw [norm_mul, Complex.norm_real]; exact mul_le_one₀ (hf1 _) (norm_nonneg _) (hb _))
  have e : ∀ ω, cis (X ω) * Φ (r ω) = (Real.cos (X ω) : ℂ) * Φ (r ω) +
      Complex.I * ((Real.sin (X ω) : ℂ) * Φ (r ω)) := fun ω => by rw [cis_eq]; ring
  simp_rw [e]
  rw [integral_add (b1 _ Real.measurable_cos fun x => Real.abs_cos_le_one x)
    ((b1 _ Real.measurable_sin fun x => Real.abs_sin_le_one x).const_mul _), integral_const_mul, a1, a2]
  conv_rhs => rw [← Complex.re_add_im ρ]
  ring

end CriticalFK.P201

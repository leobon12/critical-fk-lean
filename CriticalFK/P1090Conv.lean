import CriticalFK.P203ResidualMoments
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! P1090: conditional Gaussian characters on growing records with variance tending to zero:
the conditional means converge in measure to the variable. No integrability is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal
namespace CriticalFK.P1090

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem norm_char_le (a : ℝ) {v : ℝ} (hv : 0 ≤ v) : ‖charGaussian a v‖ ≤ 1 := by
  unfold charGaussian
  rw [Complex.norm_exp]
  refine Real.exp_le_one_iff.2 ?_
  simp
  linarith

theorem cont_char : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
  unfold charGaussian; fun_prop

theorem cis_mul_char (a v : ℝ) : cis (-a) * charGaussian a v = ((Real.exp (-(v / 2)) : ℝ) : ℂ) := by
  unfold cis charGaussian
  rw [← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem cis_re (u : ℝ) : (cis u).re = Real.cos u := by
  unfold cis; exact Complex.exp_ofReal_mul_I_re u

theorem cis_mul (a b : ℝ) : cis a * cis b = cis (a + b) := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- A null integral over the whole record stays null after multiplication by a recorded factor. -/
theorem integral_mul_eq_zero [IsFiniteMeasure μ] (hm : m ≤ mΩ) {d u : Ω → ℂ} (hd : Integrable d μ)
    (h : ∀ F, MeasurableSet[m] F → ∫ x in F, d x ∂μ = 0) (hu : StronglyMeasurable[m] u)
    (hb : ∀ x, ‖u x‖ ≤ 1) {F : Set Ω} (hF : MeasurableSet[m] F) : ∫ x in F, u x * d x ∂μ = 0 := by
  have h1 : (fun _ => (0 : ℂ)) =ᵐ[μ] μ[d | m] :=
    ae_eq_condExp_of_forall_setIntegral_eq hm hd (fun _ _ _ => integrableOn_zero)
      (fun s hs _ => by simp [h s hs]) aestronglyMeasurable_const
  have h2 := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ) hm hu hd 1
    (ae_of_all _ hb)
  have hi : Integrable (fun x => u x * d x) μ :=
    hd.bdd_mul (hu.mono hm).aestronglyMeasurable (ae_of_all _ hb)
  rw [← setIntegral_condExp hm hi hF]
  refine integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
  filter_upwards [h1, h2] with x h3 h4
  have h5 : (μ[fun x => u x * d x | m]) x = u x * (μ[d | m]) x := h4
  rw [h5, ← h3, mul_zero]; rfl

section one
variable [IsFiniteMeasure μ] (hm : m ≤ mΩ) {X a v : Ω → ℝ} (hX : Measurable X)
  (ha : Measurable[m] a) (hv : Measurable[m] v) (hv0 : ∀ᵐ x ∂μ, 0 ≤ v x)
  (h : ∀ (t : ℝ) (F : Set Ω), MeasurableSet[m] F →
    ∫ x in F, cis (t * X x) ∂μ = ∫ x in F, charGaussian (t * a x) (t ^ 2 * v x) ∂μ)
include hm hX ha hv hv0 h

theorem centered (t : ℝ) {F : Set Ω} (hF : MeasurableSet[m] F) :
    ∫ x in F, cis (t * (X x - a x)) ∂μ = ∫ x in F, ((Real.exp (-(t ^ 2 * v x / 2)) : ℝ) : ℂ) ∂μ := by
  have hcis : Measurable cis := Lib.N27_1Fin.cis_cont.measurable
  have hf : Integrable (fun x => cis (t * X x)) μ :=
    Integrable.of_bound (hcis.comp (hX.const_mul t)).aestronglyMeasurable 1
      (ae_of_all _ fun x => (Lib.N27_1Fin.norm_cis_one _).le)
  have hg : Integrable (fun x => charGaussian (t * a x) (t ^ 2 * v x)) μ := by
    refine Integrable.of_bound (cont_char.measurable.comp
      (((ha.mono hm le_rfl).const_mul t).prodMk ((hv.mono hm le_rfl).const_mul _))).aestronglyMeasurable 1 ?_
    filter_upwards [hv0] with x hx using norm_char_le _ (by positivity)
  have hu : StronglyMeasurable[m] fun x => cis (-(t * a x)) :=
    (hcis.comp (ha.const_mul t).neg).stronglyMeasurable
  have hub : ∀ x, ‖cis (-(t * a x))‖ ≤ 1 := fun x => (Lib.N27_1Fin.norm_cis_one _).le
  have h1 := integral_mul_eq_zero hm (hf.sub hg) (fun F hF => by
    simp only [Pi.sub_apply]
    rw [integral_sub hf.integrableOn hg.integrableOn, h t F hF, sub_self]) hu hub hF
  have h2 : ∀ x, cis (-(t * a x)) * (cis (t * X x) - charGaussian (t * a x) (t ^ 2 * v x)) =
      cis (t * (X x - a x)) - ((Real.exp (-(t ^ 2 * v x / 2)) : ℝ) : ℂ) := fun x => by
    rw [mul_sub, cis_mul_char, cis_mul]; congr 2; ring
  simp only [Pi.sub_apply, h2] at h1
  have hi1 : Integrable (fun x => cis (t * (X x - a x))) μ :=
    Integrable.of_bound (hcis.comp ((hX.sub (ha.mono hm le_rfl)).const_mul t)).aestronglyMeasurable 1
      (ae_of_all _ fun x => (Lib.N27_1Fin.norm_cis_one _).le)
  have hi2 : Integrable (fun x => ((Real.exp (-(t ^ 2 * v x / 2)) : ℝ) : ℂ)) μ := by
    refine (hg.bdd_mul (c := 1) (hu.mono hm).aestronglyMeasurable (ae_of_all _ hub)).congr
      (ae_of_all _ fun x => ?_)
    exact cis_mul_char _ _
  rw [integral_sub hi1.integrableOn hi2.integrableOn] at h1
  exact sub_eq_zero.1 h1

/-- The truncated second moment is at most the variance. -/
theorem second_le {η : ℝ} (hη : 0 ≤ η) :
    ∫⁻ x in {x | v x ≤ η}, ENNReal.ofReal ((X x - a x) ^ 2) ∂μ ≤ ENNReal.ofReal η * μ univ := by
  set F : Set Ω := {x | v x ≤ η}
  have hF : MeasurableSet[m] F := measurableSet_le hv measurable_const
  have hY : Measurable fun x => X x - a x := hX.sub (ha.mono hm le_rfl)
  let f : ℕ → Ω → ℝ := fun k x =>
    2 * ((k : ℝ) + 1) ^ 2 * (1 - Real.cos (1 / ((k : ℝ) + 1) * (X x - a x)))
  have hf0 : ∀ k x, 0 ≤ f k x := fun k x =>
    mul_nonneg (by positivity) (by linarith [Real.cos_le_one (1 / ((k : ℝ) + 1) * (X x - a x))])
  have hfm : ∀ k, Measurable (f k) := fun k =>
    (measurable_const.sub (Real.measurable_cos.comp (hY.const_mul _))).const_mul _
  have hlim : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 ((X x - a x) ^ 2)) := fun x => by
    set y := X x - a x
    have h1 : Tendsto (fun k : ℕ => (y * Real.sinc (1 / ((k : ℝ) + 1) * (y / 2))) ^ 2) atTop
        (𝓝 ((y * Real.sinc (0 * (y / 2))) ^ 2)) :=
      ((((Real.continuous_sinc.tendsto _).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (y / 2))).const_mul y).pow 2)
    rw [zero_mul, Real.sinc_zero, mul_one] at h1
    refine h1.congr fun k => ?_
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    show _ = 2 * ((k : ℝ) + 1) ^ 2 * (1 - Real.cos (1 / ((k : ℝ) + 1) * y))
    have e : 1 / ((k : ℝ) + 1) * y = 2 * (1 / ((k : ℝ) + 1) * (y / 2)) := by ring
    rw [e, Real.cos_two_mul, Real.cos_sq']
    by_cases hy : y = 0
    · simp only [hy, mul_zero, zero_div, Real.sin_zero, zero_mul]; norm_num
    · rw [Real.sinc_of_ne_zero (by positivity)]
      field_simp
      ring
  have hint : ∀ k, ∫⁻ x in F, ENNReal.ofReal (f k x) ∂μ ≤ ENNReal.ofReal η * μ univ := fun k => by
    set t : ℝ := 1 / ((k : ℝ) + 1)
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have ht : ((k : ℝ) + 1) * t = 1 := by simp only [t]; field_simp
    have hc : Measurable fun x => Real.cos (t * (X x - a x)) := Real.measurable_cos.comp (hY.const_mul _)
    have hcb : ∀ x, ‖Real.cos (t * (X x - a x))‖ ≤ 1 := fun x => Real.abs_cos_le_one _
    have hci : Integrable (fun x => Real.cos (t * (X x - a x))) (μ.restrict F) :=
      Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ hcb)
    have hfi : Integrable (f k) (μ.restrict F) := ((integrable_const 1).sub hci).const_mul _
    have hem : Measurable fun x => Real.exp (-(t ^ 2 * v x / 2)) :=
      Real.measurable_exp.comp ((((hv.mono hm le_rfl).const_mul _).div_const 2).neg)
    have hei : Integrable (fun x => Real.exp (-(t ^ 2 * v x / 2))) (μ.restrict F) := by
      refine Integrable.of_bound hem.aestronglyMeasurable 1 (ae_restrict_of_ae ?_)
      filter_upwards [hv0] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg (sq_nonneg t) hx])
    have h1 : ∫ x in F, Real.cos (t * (X x - a x)) ∂μ = ∫ x in F, Real.exp (-(t ^ 2 * v x / 2)) ∂μ := by
      have h2 := congrArg Complex.re (centered hm hX ha hv hv0 h t hF)
      rw [integral_complex_ofReal, Complex.ofReal_re] at h2
      rw [← h2]
      have h3 : Integrable (fun x => cis (t * (X x - a x))) (μ.restrict F) :=
        Integrable.of_bound (Lib.N27_1Fin.cis_cont.measurable.comp (hY.const_mul _)).aestronglyMeasurable 1
          (ae_of_all _ fun x => (Lib.N27_1Fin.norm_cis_one _).le)
      have h4 := integral_re h3
      simp only [RCLike.re_eq_complex_re, cis_re] at h4
      exact h4
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ (hf0 k))]
    have h5 : ∫ x in F, f k x ∂μ ≤ ∫ _ in F, η ∂μ := by
      have e : ∫ x in F, f k x ∂μ =
          ∫ x in F, 2 * ((k : ℝ) + 1) ^ 2 * (1 - Real.exp (-(t ^ 2 * v x / 2))) ∂μ := by
        rw [integral_const_mul, integral_const_mul, integral_sub (integrable_const _) hci,
          integral_sub (integrable_const _) hei, h1]
      rw [e]
      refine integral_mono_ae (((integrable_const 1).sub hei).const_mul _) (integrable_const _) ?_
      filter_upwards [ae_restrict_mem (hm _ hF)] with x hx
      have hx' : v x ≤ η := hx
      have h6 := Real.add_one_le_exp (-(t ^ 2 * v x / 2))
      calc 2 * ((k : ℝ) + 1) ^ 2 * (1 - Real.exp (-(t ^ 2 * v x / 2)))
          ≤ 2 * ((k : ℝ) + 1) ^ 2 * (t ^ 2 * v x / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (((k : ℝ) + 1) * t) ^ 2 * v x := by ring
        _ ≤ η := by rw [ht]; linarith
    refine (ENNReal.ofReal_le_ofReal h5).trans ?_
    rw [integral_const, smul_eq_mul, mul_comm, ENNReal.ofReal_mul hη, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _), Measure.restrict_apply_univ]
    exact mul_le_mul_right (measure_mono (subset_univ _)) _
  have h7 := lintegral_liminf_le (μ := μ.restrict F) (u := atTop) (f := fun k x => ENNReal.ofReal (f k x))
    fun k => (hfm k).ennreal_ofReal
  have h8 : ∀ x, liminf (fun k => ENNReal.ofReal (f k x)) atTop = ENNReal.ofReal ((X x - a x) ^ 2) :=
    fun x => ((ENNReal.continuous_ofReal.tendsto _).comp (hlim x)).liminf_eq
  simp only [h8] at h7
  refine h7.trans ?_
  exact liminf_le_of_le (by isBoundedDefault) fun b hb => by
    obtain ⟨k, hk⟩ := hb.exists
    exact hk.trans (hint k)

theorem tail_le {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 < δ) :
    μ {x | δ ≤ |X x - a x|} ≤ μ {x | η < v x} + ENNReal.ofReal η * μ univ / ENNReal.ofReal (δ ^ 2) := by
  have hY : Measurable fun x => X x - a x := hX.sub (ha.mono hm le_rfl)
  have hF : MeasurableSet {x | v x ≤ η} := measurableSet_le (hv.mono hm le_rfl) measurable_const
  have h1 := meas_ge_le_lintegral_div (μ := μ.restrict {x | v x ≤ η})
    (f := fun x => ENNReal.ofReal ((X x - a x) ^ 2)) (hY.pow_const 2).ennreal_ofReal.aemeasurable
    (ε := ENNReal.ofReal (δ ^ 2)) (by simpa using pow_pos hδ 2 |>.ne') ENNReal.ofReal_ne_top
  have h2 := h1.trans (ENNReal.div_le_div_right (second_le hm hX ha hv hv0 h hη) _)
  rw [Measure.restrict_apply' hF] at h2
  refine (measure_mono (t := {x | η < v x} ∪
    ({x | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal ((X x - a x) ^ 2)} ∩ {x | v x ≤ η})) fun x hx => ?_).trans
      ((measure_union_le _ _).trans (add_le_add_right h2 _))
  rcases lt_or_ge η (v x) with h3 | h3
  · exact Or.inl h3
  · refine Or.inr ⟨ENNReal.ofReal_le_ofReal ?_, h3⟩
    rw [← sq_abs (X x - a x)]
    exact pow_le_pow_left₀ hδ.le hx 2
end one

/-- **Vanishing conditional variance gives convergence in measure of the conditional means.** -/
theorem tendsto_of_chars [IsFiniteMeasure μ] {ℱ : ℕ → MeasurableSpace Ω} (hm : ∀ n, ℱ n ≤ mΩ)
    {X : Ω → ℝ} {a v : ℕ → Ω → ℝ} (hX : Measurable X)
    (ha : ∀ n, Measurable[ℱ n] (a n)) (hv : ∀ n, Measurable[ℱ n] (v n)) (hv0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ v n x)
    (h : ∀ n (t : ℝ) (F : Set Ω), MeasurableSet[ℱ n] F →
      ∫ x in F, cis (t * X x) ∂μ = ∫ x in F, charGaussian (t * a n x) (t ^ 2 * v n x) ∂μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n x => X x - a n x) atTop (fun _ => 0) := by
  have h1 : TendstoInMeasure μ v atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun n => ((hv n).mono (hm n) le_rfl).aestronglyMeasurable) hlim
  rw [tendstoInMeasure_iff_norm] at h1 ⊢
  intro δ hδ
  simp only [sub_zero, Real.norm_eq_abs] at h1 ⊢
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hdiv : Tendsto (fun η : ℝ => ENNReal.ofReal η * μ univ / ENNReal.ofReal (δ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun η : ℝ => ENNReal.ofReal η * (μ univ / ENNReal.ofReal (δ ^ 2))) (𝓝 0)
        (𝓝 (ENNReal.ofReal 0 * (μ univ / ENNReal.ofReal (δ ^ 2)))) := by
      refine ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 0) (Or.inr ?_)
      exact (ENNReal.div_lt_top (measure_ne_top _ _) (by simpa using pow_pos hδ 2 |>.ne')).ne
    rw [ENNReal.ofReal_zero, zero_mul] at h2
    simpa only [mul_div_assoc] using h2.mono_left nhdsWithin_le_nhds
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨η, hη1, hη⟩ := ((hdiv.eventually_lt_const hε2).and self_mem_nhdsWithin).exists
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 (h1 η hη)) (ε / 2) hε2
  refine ⟨N, fun n hn => (tail_le (hm n) hX (ha n) (hv n) (hv0 n) (h n) (le_of_lt hη) hδ).trans ?_⟩
  refine (add_le_add ((measure_mono fun x hx => ?_).trans (hN n hn)) hη1.le).trans (ENNReal.add_halves ε).le
  exact (le_of_lt (show η < v n x from hx)).trans (le_abs_self _)

#print axioms tendsto_of_chars
end CriticalFK.P1090

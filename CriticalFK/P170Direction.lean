import MoT.Pf.S02_C6
import InteractingSLE.Spec.ZhanGT4.DualTimeChangeBM
import InteractingSLE.Spec.ZhanGT4.A1RefCDBrownian

/-! P170: planar Brownian motion through its one-dimensional projections. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped ENNReal NNReal ComplexConjugate RealInnerProductSpace
namespace CriticalFK.P170

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℂ}

theorem planarGaussian_re (v : ℝ≥0) : (planarGaussian v).map Complex.re = gaussianReal 0 v := by
  rw [planarGaussian, Measure.map_map Complex.measurable_re (MeasurableEquiv.measurable _)]
  have : Complex.re ∘ Complex.measurableEquivRealProd.symm = Prod.fst := by
    funext p; simp [Complex.measurableEquivRealProd]
  rw [this, Measure.map_fst_prod, measure_univ, one_smul]

/-- The projection on the direction `e`. -/
def along (e : ℂ) (w : ℂ) : ℝ := (conj e * w).re

theorem along_sub (e v w : ℂ) : along e (v - w) = along e v - along e w := by
  simp [along, mul_sub]

theorem continuous_along (e : ℂ) : Continuous (along e) :=
  Complex.continuous_re.comp (continuous_const.mul continuous_id)

theorem planarGaussian_along {e : ℂ} (he : ‖e‖ = 1) (v : ℝ≥0) :
    (planarGaussian v).map (along e) = gaussianReal 0 v := by
  have h : ‖conj e‖ = 1 := by rwa [Complex.norm_conj]
  have h1 : along e = Complex.re ∘ fun z => conj e * z := rfl
  rw [h1, ← Measure.map_map Complex.measurable_re (measurable_const_mul _),
    MoT.Pf.S02_C6.planarGaussian_map_mul h, planarGaussian_re]

/-- Every projection of a planar Brownian motion is a Brownian motion. -/
theorem direction_bm (hB : IsPlanarBrownian 𝓕 B P) {e : ℂ} (he : ‖e‖ = 1) :
    IsFilteredBrownianReal 𝓕 (fun t ω => along e (B t ω - B 0 ω)) P := by
  have := hB.isProbabilityMeasure
  have hsub (s t : ℝ≥0) : (fun ω => along e (B t ω - B 0 ω) - along e (B s ω - B 0 ω)) =
      along e ∘ fun ω => B t ω - B s ω := by
    funext ω
    simp only [Function.comp, along_sub]; ring
  refine ZhanGT4.A1RefCD.isFilteredBrownianReal_of_gaussian_increments (fun t => ?_)
    (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_) (fun s t hst => ?_) fun s t hst => ?_
  · exact (continuous_along e).measurable.comp
      ((hB.measurable t).sub ((hB.measurable 0).mono (𝓕.mono zero_le) le_rfl))
  · simp [along]
  · exact (continuous_along e).comp ((hB.continuous ω).sub continuous_const)
  · rw [hsub]
    refine ⟨((continuous_along e).measurable.comp (hB.measurable_sub s t)).aemeasurable, ?_⟩
    rw [← Measure.map_map (continuous_along e).measurable (hB.measurable_sub s t), hB.map_sub s t hst,
      planarGaussian_along he]
  · rw [hsub, ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_left (hB.indep s t hst)
      (MeasurableSpace.comap_mono (continuous_along e).measurable.comap_le)

/-- A continuous process whose projections are all Brownian motions of the same filtration is a
planar Brownian motion. -/
theorem planar_of_directions [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℂ} (z : ℂ)
    (hc : ∀ ω, Continuous (Z · ω))
    (h : ∀ e : ℂ, ‖e‖ = 1 → IsFilteredBrownianReal 𝓕 (fun t ω => along e (Z t ω - z)) P) :
    IsPlanarBrownian 𝓕 Z P := by
  have hm (t : ℝ≥0) : Measurable[𝓕 t] (Z t) := by
    have h1 : Measurable[𝓕 t] fun ω => along 1 (Z t ω - z) := (h 1 (by simp)).2.1 t
    have h2 : Measurable[𝓕 t] fun ω => along Complex.I (Z t ω - z) := (h Complex.I (by simp)).2.1 t
    have e : Z t = fun ω => z + (((along 1 (Z t ω - z) : ℝ) : ℂ) +
        ((along Complex.I (Z t ω - z) : ℝ) : ℂ) * Complex.I) := by
      funext ω
      apply Complex.ext <;> simp [along]
    rw [e]
    exact measurable_const.add ((Complex.measurable_ofReal.comp h1).add
      ((Complex.measurable_ofReal.comp h2).mul_const _))
  have hm' (t : ℝ≥0) : Measurable (Z t) := (hm t).mono (𝓕.le t) le_rfl
  have hd (s t : ℝ≥0) : Measurable fun ω => Z t ω - Z s ω := (hm' t).sub (hm' s)
  -- the law of the increment on an event of the past
  have key : ∀ s t : ℝ≥0, s ≤ t → ∀ A, MeasurableSet[𝓕 s] A →
      (P.restrict A).map (fun ω => Z t ω - Z s ω) = P A • planarGaussian (t - s) := by
    intro s t hst A hA
    have hAm := 𝓕.le s A hA
    have : IsFiniteMeasure (P A • planarGaussian (t - s)) :=
      ⟨by rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact measure_lt_top P A⟩
    refine Measure.ext_of_charFun (funext fun ξ => ?_)
    obtain ⟨e, he, hξ⟩ : ∃ e : ℂ, ‖e‖ = 1 ∧ ξ = (‖ξ‖ : ℂ) * e := by
      by_cases h0 : ξ = 0
      · exact ⟨1, by simp, by simp [h0]⟩
      · refine ⟨ξ / ‖ξ‖, ?_, ?_⟩
        · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
        · rw [mul_div_cancel₀]; exact_mod_cast norm_ne_zero_iff.2 h0
    have hin (w : ℂ) : (⟪w, ξ⟫ : ℝ) = ‖ξ‖ * along e w := by
      rw [Complex.inner, along]
      conv_lhs => rw [hξ]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hB := h e he
    have hinc : (fun ω => along e (Z t ω - z) - along e (Z s ω - z)) =
        fun ω => along e (Z t ω - Z s ω) := by
      funext ω; simp only [along_sub]; ring
    have hind := hB.2.2 s t hst
    rw [hinc] at hind
    have hlaw : P.map (fun ω => along e (Z t ω - Z s ω)) = gaussianReal 0 (t - s) := by
      rw [← hinc]
      exact by
        have h3 := (hB.1.toIsPreBrownianReal.hasLaw_sub t s).map_eq
        have h4 : nndist t.1 s.1 = t - s := by
          apply NNReal.coe_injective
          change ((nndist (t : ℝ) (s : ℝ) : ℝ≥0) : ℝ) = _
          rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)),
            NNReal.coe_sub hst]
        rw [h4] at h3
        exact h3
    have hmΔ : Measurable fun ω => along e (Z t ω - Z s ω) := (continuous_along e).measurable.comp (hd s t)
    -- the restricted law of the projection
    have hres : (P.restrict A).map (fun ω => along e (Z t ω - Z s ω)) = P A • gaussianReal 0 (t - s) := by
      ext E hE
      rw [Measure.map_apply hmΔ hE, Measure.restrict_apply (hmΔ hE), Measure.smul_apply, smul_eq_mul,
        ← hlaw, Measure.map_apply hmΔ hE, mul_comm]
      exact (Indep_iff _ _ _).1 hind _ _ ⟨E, hE, rfl⟩ hA
    have h1 : charFun ((P.restrict A).map fun ω => Z t ω - Z s ω) ξ =
        charFun ((P.restrict A).map fun ω => along e (Z t ω - Z s ω)) ‖ξ‖ := by
      rw [charFun_apply, charFun_apply_real, integral_map (hd s t).aemeasurable (by fun_prop),
        integral_map hmΔ.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [hin]; push_cast; ring_nf
    rw [h1, hres, charFun_apply_real, integral_smul_measure, ← charFun_apply_real, charFun_gaussianReal,
      charFun_apply, integral_smul_measure, ← charFun_apply, MoT.Pf.S02_C6.charFun_planarGaussian]
    congr 2
    push_cast; ring
  have hlaw (s t : ℝ≥0) (hst : s ≤ t) : P.map (fun ω => Z t ω - Z s ω) = planarGaussian (t - s) := by
    have := key s t hst univ MeasurableSet.univ
    rwa [Measure.restrict_univ, measure_univ, one_smul] at this
  refine ⟨hm, hc, fun s t hst => ?_, hlaw⟩
  rw [Indep_iff]
  rintro _ A ⟨E, hE, rfl⟩ hA
  have h1 := congrArg (fun μ : Measure ℂ => μ E) (key s t hst A hA)
  simp only [Measure.map_apply (hd s t) hE, Measure.restrict_apply (hd s t hE), Measure.smul_apply,
    smul_eq_mul] at h1
  rw [h1, ← hlaw s t hst, Measure.map_apply (hd s t) hE, mul_comm]

end CriticalFK.P170

import CriticalFK.P620Core
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! The analytic passage from the pointwise E4 limit to the integrated limit. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P620

/-- The exact Jacobian of `t = T/p²`, also for infinite integrals. -/
theorem time_rescale (f : ℝ → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    ∫⁻ T : ℝ, f (T / p ^ 2) = ENNReal.ofReal (p ^ 2) * ∫⁻ t : ℝ, f t := by
  have hn : (p ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hp.ne')
  have h := lintegral_map_equiv (μ := (volume : Measure ℝ)) f
    (Homeomorph.mulRight₀ (p ^ 2)⁻¹ hn).toMeasurableEquiv
  change (∫⁻ t, f t ∂Measure.map (fun t => t * (p ^ 2)⁻¹) volume) =
    ∫⁻ t : ℝ, f (t * (p ^ 2)⁻¹) at h
  rw [Real.map_volume_mul_right hn, lintegral_smul_measure] at h
  simpa only [inv_inv, abs_of_nonneg (sq_nonneg p), smul_eq_mul,
    div_eq_mul_inv] using h.symm

theorem scaled_aemeasurable {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f volume) {p : ℝ} (hp : 0 < p) :
    AEMeasurable (fun T => f (T / p ^ 2)) volume := by
  have hm : AEMeasurable f (Measure.map (fun T : ℝ => T / p ^ 2) volume) := by
    simp only [div_eq_mul_inv, Real.map_volume_mul_right
      (inv_ne_zero (pow_ne_zero 2 hp.ne'))]
    exact hf.smul_measure _
  exact hm.comp_aemeasurable' (by fun_prop)

theorem majorant_finite {q C : ℝ} (hq : 1 < q) (hq' : q < 3 / 2) (hC : 0 < C) :
    (∫⁻ T : ℝ, ENNReal.ofReal (C * (1 + |T|) ^ (-3 / (2 * q)))) < ⊤ := by
  have hq0 : 0 < 2 * q := by linarith
  have hexp : (1 : ℝ) < 3 / (2 * q) := (lt_div_iff₀ hq0).2 (by linarith)
  have hi := finite_integral_one_add_norm (E := ℝ) (μ := (volume : Measure ℝ))
    (r := 3 / (2 * q)) (by simpa using hexp)
  simp_rw [ENNReal.ofReal_mul hC.le]
  rw [lintegral_const_mul _ (by fun_prop)]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  simpa only [Real.norm_eq_abs, neg_div] using hi

theorem integrated_limit
    (hm : ∀ p : ℝ, 0 < p → AEMeasurable (S49.seamMoment p) volume)
    (hb : S49.E4_bound) (hl : S49.E4_limit) :
    Tendsto (fun p : ℝ => ENNReal.ofReal (p ^ 2) * ∫⁻ t : ℝ, S49.seamMoment p t)
      (𝓝[>] 0) (𝓝 4) := by
  obtain ⟨q, p₁, C, hq, hq', hp₁, hC, hdom⟩ := hb
  have hp : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p := eventually_mem_nhdsWithin
  have hp' : ∀ᶠ p : ℝ in 𝓝[>] 0, p ≤ p₁ :=
    (eventually_le_nhds hp₁).filter_mono nhdsWithin_le_nhds
  have hmeas : ∀ᶠ p : ℝ in 𝓝[>] 0,
      AEMeasurable (fun T => S49.seamMoment p (T / p ^ 2)) volume :=
    hp.mono fun p hp => scaled_aemeasurable (hm p hp) hp
  have hbound : ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ᵐ T : ℝ,
      S49.seamMoment p (T / p ^ 2) ≤
        ENNReal.ofReal (C * (1 + |T|) ^ (-3 / (2 * q))) := by
    filter_upwards [hp, hp'] with p hp hp'
    exact ae_of_all _ (hdom p ⟨hp, hp'⟩)
  have hpoint : ∀ᵐ T : ℝ,
      Tendsto (fun p => S49.seamMoment p (T / p ^ 2)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (S08.greenIntegrand T))) :=
    (ae_iff.2 (by simp) : ∀ᵐ T : ℝ, T ≠ 0).mono fun T hT => hl.1 T hT
  have h := tendsto_lintegral_filter_of_dominated_convergence'
    (fun T : ℝ => ENNReal.ofReal (C * (1 + |T|) ^ (-3 / (2 * q))))
    hmeas hbound (majorant_finite hq hq' hC).ne hpoint
  rw [hl.2] at h
  exact h.congr' (hp.mono fun p hp => time_rescale (S49.seamMoment p) hp)

end CriticalFK.P620

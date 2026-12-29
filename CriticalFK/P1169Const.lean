import CriticalFK.P1169Limit

/-! P1169: the constant trace from centered sleeves whose means are right
outside smaller and smaller neighbourhoods of one point. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P1169
open S10 P205

variable {f : SphereMap} {V : Region} {U : Window}

theorem weight_int (hf : Extended f disc V) (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ)
    {m : ℂ → ℝ} (hm : Measurable m) {K b : ℝ} (hK : ∀ z, |m z - b| ≤ K) :
    ∀ᶠ n in atTop, Integrable fun p : ℝ × ℝ => prof p.1 * ψ p.2 * (m (look f θ n p) - b) := by
  filter_upwards [look_aem hf θ] with n hn
  have h1 := (weight_integrable hψ).aestronglyMeasurable.mul
    ((hm.comp_aemeasurable hn).sub_const b).aestronglyMeasurable
  refine ((weight_integrable hψ).abs.mul_const K).mono' (h1.congr (ae_of_all _ fun p => ?_))
    (ae_of_all _ fun p => ?_)
  · by_cases hp : p ∈ (Prod.fst ⁻¹' Ioo (0:ℝ) 1 : Set (ℝ × ℝ))
    · simp only [Pi.mul_apply, Function.comp_apply, indicator_of_mem hp]
    · simp only [Pi.mul_apply, prof_zero (show p.1 ∉ Ioo (0:ℝ) 1 from hp), zero_mul]
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _)

/-- The part of the angles near the exceptional point. -/
theorem near_le {θ : ℝ} {ψ : ℝ → ℝ} (hψ : AngularTest ψ) {m : ℂ → ℝ} {K b : ℝ}
    (hK : ∀ z, |m z - b| ≤ K) {E : Set ℝ} (hE : MeasurableSet E) (n : ℕ) :
    |∫ p in Prod.snd ⁻¹' E, prof p.1 * ψ p.2 * (m (look f θ n p) - b)| ≤
      K * ∫ t, E.indicator (fun t => |ψ t|) t := by
  have hint := (hψ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hψ.2.1).abs
  have h1 : ∫ p : ℝ × ℝ, prof p.1 * (K * E.indicator (fun t => |ψ t|) p.2) =
      K * ∫ t, E.indicator (fun t => |ψ t|) t := by
    have h := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) prof
      (fun t => K * E.indicator (fun t => |ψ t|) t)
    rw [prof_integral, one_mul, integral_const_mul] at h
    exact h
  rw [← h1, ← integral_indicator (measurable_snd hE)]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    (prof_integrable.mul_prod ((hint.indicator hE).const_mul K)) (ae_of_all _ fun p => ?_)
  by_cases hp : p.2 ∈ E
  · rw [indicator_of_mem (show p ∈ Prod.snd ⁻¹' E from hp), indicator_of_mem hp, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_nonneg (prof_nonneg _)]
    calc prof p.1 * |ψ p.2| * |m (look f θ n p) - b| ≤ prof p.1 * |ψ p.2| * K :=
          mul_le_mul_of_nonneg_left (hK _) (mul_nonneg (prof_nonneg _) (abs_nonneg _))
      _ = _ := by ring
  · rw [indicator_of_notMem (show p ∉ Prod.snd ⁻¹' E from hp), indicator_of_notMem hp, mul_zero,
      mul_zero, norm_zero]

theorem trace_of_means (hf : Extended f disc V) (hi : InjOn f (closure disc))
    (hVU : frontier V ⊆ onSphere U) {h : Fld U} {b C : ℝ} (x : ℂ)
    (H : ∀ δ > 0, ∃ m : ℂ → ℝ, Measurable m ∧ (∀ z, |m z| ≤ C) ∧
      (∀ θ : ℝ, ∀ ψ : ℝ → ℝ, AngularTest ψ →
        Tendsto (fun n => h (transportedSleeve U f θ n ψ) -
          ∫ z, m z * transportedSleeve U f θ n ψ z) atTop (𝓝 0)) ∧
      ∀ y, pt y ∈ frontier V → δ ≤ ‖y - x‖ → ∀ᶠ z in 𝓝 y, pt z ∈ V → m z = b) :
    AngularTrace h f b := by
  intro θ ψ hψ
  set K := C + |b| with hKd
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hI := (rim_small hf hi hVU θ x hψ).const_mul K
  rw [mul_zero] at hI
  obtain ⟨j, hj⟩ := (hI.eventually_lt_const (show (0:ℝ) < ε / 3 by positivity)).exists
  obtain ⟨m, hm, hC, hcen, hb⟩ := H (1 / ((j : ℝ) + 1)) (by positivity)
  have hK (z : ℂ) : |m z - b| ≤ K := (abs_sub _ _).trans (by linarith [hC z])
  set E : Set ℝ := {t | ‖rimPoint f θ t - x‖ < 1 / ((j : ℝ) + 1)} with hEd
  have hE : MeasurableSet E :=
    (isOpen_lt ((rim_continuous hf hVU θ).sub continuous_const).norm continuous_const).measurableSet
  have hfar := far_tendsto hf hVU θ hψ hm hK hE fun t ht =>
    hb _ (by rw [← rim_spec hf hVU θ t]; exact circle_frontier hf (cis_norm _)) (not_lt.1 ht)
  have h1 := Metric.tendsto_nhds.1 (hcen θ ψ hψ) (ε / 3) (by positivity)
  have h2 := Metric.tendsto_nhds.1 hfar (ε / 3) (by positivity)
  filter_upwards [h1, h2, sleeve_coe hf U hVU θ hψ, transported hf θ hψ, mass_sleeve hf θ hψ,
    weight_int hf θ hψ hm hK] with n h1 h2 h3 h4 h5 h6
  rw [Real.dist_eq, sub_zero] at h1 h2
  have h7 : ∫ z, (m z - b) * transportedSleeve ⊤ f θ n ψ z =
      ∫ p : ℝ × ℝ, prof p.1 * ψ p.2 * (m (look f θ n p) - b) := by
    rw [h4.2 fun z => m z - b, sleeve_polar n hψ fun w => m (localCoord f (cis θ * w)) - b]
    rfl
  have hEm : MeasurableSet (Prod.snd ⁻¹' E : Set (ℝ × ℝ)) := measurable_snd hE
  rw [← integral_add_compl hEm h6, ← integral_indicator hEm.compl] at h7
  have h8 : ∫ z, m z * transportedSleeve U f θ n ψ z =
      (∫ z, (m z - b) * transportedSleeve ⊤ f θ n ψ z) + b * ∫ t, ψ t := by
    have hφ : Integrable fun z => transportedSleeve ⊤ f θ n ψ z :=
      (transportedSleeve ⊤ f θ n ψ).continuous.integrable_of_hasCompactSupport
        (transportedSleeve ⊤ f θ n ψ).hasCompactSupport
    have hmφ : Integrable fun z => m z * transportedSleeve ⊤ f θ n ψ z :=
      hφ.bdd_mul hm.aestronglyMeasurable (ae_of_all _ fun z => hC z)
    have e : (∫ z, transportedSleeve ⊤ f θ n ψ z) = ∫ t, ψ t := h5
    rw [h3, ← e, ← integral_const_mul, ← integral_add _ (hφ.const_mul b)]
    · exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)
    · exact (hmφ.sub (hφ.const_mul b)).congr (ae_of_all _ fun z => by
        simp only [Pi.sub_apply, sub_mul])
  have h9 := near_le (f := f) (θ := θ) hψ hK hE n
  rw [Real.dist_eq]
  rw [h8, h7] at h1
  have h2' := abs_lt.1 h2
  have h1' := abs_lt.1 h1
  have h9' := abs_le.1 (h9.trans hj.le)
  rw [abs_lt]
  simp only [preimage_compl] at h2'
  constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2, h9'.1, h9'.2]

end CriticalFK.P1169

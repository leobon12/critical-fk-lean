import CriticalFK.P1169Mean

/-! P1169: the constant trace, by dominated convergence away from the
exceptional angles. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P1169
open S10 P205

variable {f : SphereMap} {V : Region} {U : Window}

/-- The point of the plane which carries the sleeve coordinates `p`. -/
def look (f : SphereMap) (θ : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℂ := localCoord f (cis θ * spot n p)

theorem look_aem (hf : Extended f disc V) (θ : ℝ) : ∀ᶠ n in atTop,
    AEMeasurable (fun p => (Prod.fst ⁻¹' Ioo (0:ℝ) 1).indicator (look f θ n) p) := by
  obtain ⟨ρ, -, hρ, hfin⟩ := exists_collar hf
  filter_upwards [width_eventually hρ] with n hn
  have hS : MeasurableSet (Prod.fst ⁻¹' Ioo (0:ℝ) 1 : Set (ℝ × ℝ)) := measurable_fst measurableSet_Ioo
  refine (aemeasurable_indicator_iff hS).2 (ContinuousOn.aemeasurable ?_ hS)
  intro p hp
  have h1 := spot_mem n hn hp
  have h2 : cis θ * spot n p ∈ finDisc f :=
    ⟨by rw [norm_cis_mul]; exact h1.2, hfin _ (by rw [norm_cis_mul]; exact h1.1)
      (by rw [norm_cis_mul]; exact h1.2)⟩
  exact (ContinuousAt.comp (g := localCoord f) (f := fun p => cis θ * spot n p) (local_cont hf h2)
    (continuous_const.mul (spot_continuous n)).continuousAt).continuousWithinAt

theorem look_tendsto (hf : Extended f disc V) (hVU : frontier V ⊆ onSphere U) (θ : ℝ)
    {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => look f θ n p) atTop (𝓝 (rimPoint f θ p.2)) ∧
      ∀ᶠ n in atTop, pt (look f θ n p) ∈ V := by
  obtain ⟨ρ, -, hρ, hfin⟩ := exists_collar hf
  have hin : ∀ᶠ n in atTop, cis θ * spot n p ∈ finDisc f := by
    filter_upwards [width_eventually hρ] with n hn
    have h1 := spot_mem n hn hp
    exact ⟨by rw [norm_cis_mul]; exact h1.2, hfin _ (by rw [norm_cis_mul]; exact h1.1)
      (by rw [norm_cis_mul]; exact h1.2)⟩
  refine ⟨(local_tendsto hf (cis_norm (θ + p.2)).le (rim_spec hf hVU θ p.2)).comp
    (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩), hin.mono fun n hn => local_mem hf hn⟩
  · have h1 : Tendsto (fun n => ((1 - sleeveWidth n * (1 + p.1) : ℝ) : ℂ)) atTop (𝓝 1) := by
      have := (width_tendsto.mul_const (1 + p.1)).const_sub 1
      rw [zero_mul, sub_zero] at this
      exact_mod_cast (Complex.continuous_ofReal.tendsto _).comp this
    have h2 := (h1.mul_const (cis p.2)).const_mul (cis θ)
    have h3 : cis θ * (1 * cis p.2) = cis (θ + p.2) := by
      unfold cis
      rw [one_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rwa [h3] at h2
  · exact hin.mono fun n hn => mem_closedBall_zero_iff.2 hn.1.le

/-- The part of the angles away from the exceptional point. -/
theorem far_tendsto (hf : Extended f disc V) (hVU : frontier V ⊆ onSphere U) (θ : ℝ)
    {ψ : ℝ → ℝ} (hψ : AngularTest ψ) {m : ℂ → ℝ} (hm : Measurable m) {K b : ℝ}
    (hK : ∀ z, |m z - b| ≤ K) {E : Set ℝ} (hE : MeasurableSet E)
    (hb : ∀ t ∉ E, ∀ᶠ z in 𝓝 (rimPoint f θ t), pt z ∈ V → m z = b) :
    Tendsto (fun n => ∫ p : ℝ × ℝ, (Prod.snd ⁻¹' Eᶜ).indicator
      (fun p => prof p.1 * ψ p.2 * (m (look f θ n p) - b)) p) atTop (𝓝 0) := by
  have hEm : MeasurableSet (Prod.snd ⁻¹' Eᶜ : Set (ℝ × ℝ)) := measurable_snd hE.compl
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure (ℝ × ℝ)))
    (l := atTop) (f := fun _ => (0 : ℝ))
    (F := fun n p => (Prod.snd ⁻¹' Eᶜ).indicator
      (fun p => prof p.1 * ψ p.2 * (m (look f θ n p) - b)) p)
    (fun p => |prof p.1 * ψ p.2| * K) ?_ ?_ ((weight_integrable hψ).abs.mul_const K) ?_
  · simpa using h
  · filter_upwards [look_aem hf θ] with n hn
    refine AEStronglyMeasurable.indicator ?_ hEm
    have h1 := (weight_integrable hψ).aestronglyMeasurable.mul
      ((hm.comp_aemeasurable hn).sub_const b).aestronglyMeasurable
    refine h1.congr (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ (Prod.fst ⁻¹' Ioo (0:ℝ) 1 : Set (ℝ × ℝ))
    · simp only [Pi.mul_apply, Function.comp_apply, indicator_of_mem hp]
    · simp only [Pi.mul_apply, prof_zero (show p.1 ∉ Ioo (0:ℝ) 1 from hp), zero_mul]
  · refine Eventually.of_forall fun n => ae_of_all _ fun p => ?_
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _)
  · refine ae_of_all _ fun p => ?_
    by_cases hp : p.1 ∈ Ioo (0:ℝ) 1
    · by_cases ht : p.2 ∈ E
      · refine tendsto_const_nhds.congr fun n => ?_
        rw [indicator_of_notMem (by simpa using ht)]
      · obtain ⟨h1, h2⟩ := look_tendsto hf hVU θ hp
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h1.eventually (hb _ ht), h2] with n h3 h4
        rw [indicator_of_mem (show p ∈ Prod.snd ⁻¹' Eᶜ from ht), h3 h4, sub_self, mul_zero]
    · refine tendsto_const_nhds.congr fun n => ?_
      by_cases ht : p ∈ (Prod.snd ⁻¹' Eᶜ : Set (ℝ × ℝ))
      · rw [indicator_of_mem ht, prof_zero hp, zero_mul, zero_mul]
      · rw [indicator_of_notMem ht]

end CriticalFK.P1169

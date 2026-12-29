import CriticalFK.P51Probability
import CriticalFK.P52CylinderArea

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P51
open S01

theorem criticalCylinderMeasure_eq {ω : ShapeSample}
    (hc : Continuous (radialDeficit 0 ω)) :
    criticalChaos (chargedCylinder 2 (cylinderShape 0 ω)) =
      criticalCylinderMeasure ω := by
  rw [P52.charged_shape, P52.criticalChaos_weyl]
  · congr 1
    funext z
    congr 2
    ring
  · exact ((P47.measurable_radial_plane 0).comp
      (measurable_const.prodMk measurable_id)).neg
  · exact (hc.comp_continuousOn P52.continuousOn_lognorm).neg

/-- The cylinder identification already excludes the infinite-total fallback.
The zero-total fallback is a separate nondegeneracy issue. -/
theorem criticalTotal_finite_of (hD : CriticalFK.S01.U2_5_DerivativeCylinder) :
    ∀ᵐ ω ∂shapeLaw, criticalTotal ω < ⊤ := by
  filter_upwards [hD.1, P52.ae_radial_continuous 0] with ω hω hc
  apply lt_top_iff_ne_top.mpr
  intro ht
  have he : criticalCylinderField ω = cylinderShape 0 ω := by
    simp only [criticalCylinderField, ht, ENNReal.toReal_top, Real.log_zero,
      neg_zero, zero_div]
    ext φ
    simp only [Lib.N25_2Pin.shift_apply, zero_mul, add_zero]
  rw [he, criticalCylinderMeasure_eq hc] at hω
  have hnorm : normalizedCylinderArea ω = 0 := by
    simp [normalizedCylinderArea, ht]
  have hz : criticalTotal ω = 0 := by
    unfold criticalTotal
    rw [hω, hnorm]
    rfl
  exact ENNReal.zero_ne_top (hz.symm.trans ht)

theorem observationSampleLaw_probability_of_nonzero
    (hD : CriticalFK.S01.U2_5_DerivativeCylinder)
    (hpos : ∀ᵐ ω ∂shapeLaw, criticalTotal ω ≠ 0)
    {q : ℝ → ℝ} (hq : SmoothTranslationDensity q) (k m : ℕ)
    (V : Fin m → Window) (ρ : ∀ i, Test (V i)) (hV : ∀ i, V i ≤ deletedPlane) :
    IsProbabilityMeasure (observationSampleLaw k m q V ρ) := by
  apply observationSampleLaw_probability (q := q) _ hq k m V ρ hV
  filter_upwards [hpos, criticalTotal_finite_of hD] with ω hp hf
  constructor
  change (criticalTotal ω)⁻¹ * criticalTotal ω = 1
  exact ENNReal.inv_mul_cancel hp hf.ne

/-- Positive total mass is necessary for the probability clause, including
when every sampling patch is empty. -/
theorem criticalTotal_nonzero_of_probability
    {q : ℝ → ℝ} (hq : SmoothTranslationDensity q) {k m : ℕ} (hk : 1 ≤ k)
    (V : Fin m → Window) (ρ : ∀ i, Test (V i)) (hV : ∀ i, V i ≤ deletedPlane)
    (hprob : IsProbabilityMeasure (observationSampleLaw k m q V ρ)) :
    ∀ᵐ ω ∂shapeLaw, criticalTotal ω ≠ 0 := by
  haveI := hprob
  haveI := smoothDensity_probability hq
  haveI : IsProbabilityMeasure (translatedLaw shapeLaw q) := by
    unfold translatedLaw
    infer_instance
  have hi : (∫⁻ x, (translatedCriticalArea x univ) ^ k ∂translatedLaw shapeLaw q) = 1 := by
    rw [← observationSampleLaw_univ q V ρ hV]
    exact measure_univ
  have he : (fun x => (translatedCriticalArea x univ) ^ k) =ᵐ[translatedLaw shapeLaw q]
      fun _ => (1 : ℝ≥0∞) := by
    apply ae_eq_of_ae_le_of_lintegral_le
      (ae_of_all _ fun x => pow_le_one₀ zero_le (translatedCriticalArea_le_one x))
    · rw [hi]
      exact ENNReal.one_ne_top
    · exact measurable_const.aemeasurable
    · simp only [lintegral_const, measure_univ, mul_one, hi, le_refl]
  have hn : ∀ᵐ x ∂translatedLaw shapeLaw q, criticalTotal x.1 ≠ 0 := by
    filter_upwards [he] with x hx ht
    have hm : translatedCriticalArea x univ = 0 := by
      have hscale : Measurable (fun z : ℂ => (Real.exp x.2 : ℂ) * z) :=
        measurable_const.mul measurable_id
      rw [translatedCriticalArea, translateArea,
        Measure.map_apply hscale MeasurableSet.univ,
        preimage_univ, normalizedCylinderArea, Measure.smul_apply]
      change (criticalTotal x.1)⁻¹ * criticalTotal x.1 = 0
      simp [ht]
    rw [hm, zero_pow (by omega)] at hx
    exact zero_ne_one hx
  have ha := Measure.ae_ae_of_ae_prod hn
  filter_upwards [ha] with ω hω
  exact hω.exists.choose_spec

theorem observationSampleLaw_probability_iff
    (hD : CriticalFK.S01.U2_5_DerivativeCylinder)
    {q : ℝ → ℝ} (hq : SmoothTranslationDensity q) {k m : ℕ} (hk : 1 ≤ k)
    (V : Fin m → Window) (ρ : ∀ i, Test (V i)) (hV : ∀ i, V i ≤ deletedPlane) :
    IsProbabilityMeasure (observationSampleLaw k m q V ρ) ↔
      ∀ᵐ ω ∂shapeLaw, criticalTotal ω ≠ 0 :=
  ⟨criticalTotal_nonzero_of_probability hq hk V ρ hV,
    fun hpos => observationSampleLaw_probability_of_nonzero hD hpos hq k m V ρ hV⟩

#print axioms criticalTotal_finite_of
#print axioms observationSampleLaw_probability_of_nonzero
#print axioms observationSampleLaw_probability_iff

end CriticalFK.P51

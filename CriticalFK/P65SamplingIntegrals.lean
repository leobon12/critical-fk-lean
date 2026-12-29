import CriticalFK.P65UnitTests

/-! Identifying the unit-area tests with the two sampling laws. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P65
open ST2 S33

theorem lintegral_threeAreaMarks_reordered (μ : Measure Sphere) [SFinite μ]
    {f : (Fin 3 → Sphere) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂threeAreaMarks μ = ∫⁻ r, ∫⁻ x, ∫⁻ z, f ![x, z, r] ∂μ ∂μ ∂μ := by
  have h3 : Measurable (fun q : Sphere × (Sphere × Sphere) => ![q.1, q.2.1, q.2.2]) :=
    measurable_triple_map measurable_fst measurable_snd.fst measurable_snd.snd
  unfold threeAreaMarks
  have hm3 : Measurable (fun q : Sphere × (Sphere × Sphere) => f ![q.1, q.2.1, q.2.2]) := hf.comp h3
  rw [lintegral_map hf h3, lintegral_prod _ hm3.aemeasurable]
  have he (x : Sphere) : (∫⁻ q : Sphere × Sphere, f ![x, q.1, q.2] ∂μ.prod μ) =
      ∫⁻ r, ∫⁻ z, f ![x, z, r] ∂μ ∂μ := by
    exact lintegral_prod_symm _
      ((hf.comp (measurable_triple_map measurable_const measurable_fst measurable_snd)).aemeasurable)
  simp_rw [he]
  apply lintegral_lintegral_swap
  exact ((hf.comp (measurable_triple_map measurable_fst.fst measurable_snd
    measurable_fst.snd)).lintegral_prod_right').aemeasurable

theorem end_lintegral_plain {γ : ℝ} (hs : SubcriticalSetup γ)
    {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ s, Φ s ∂(endSamples γ).map (subcriticalState γ) =
      ∫⁻ h, plainEnd γ Φ h ∂ordinarySphere γ := by
  rw [lintegral_map hΦ (measurable_subcriticalState γ)]
  have he : (fun s => Φ (subcriticalState γ s)) =ᵐ[endSamples γ]
      fun s => plainMarked γ Φ s.1 s.2 := by
    filter_upwards [end_distinct hs] with s hp
    simp only [plainMarked, if_pos hp]
  rw [lintegral_congr_ae he]
  change (∫⁻ s, plainMarked γ Φ s.1 s.2 ∂(ordinarySphere γ).bind
    (fun h => (originalArea γ h).map fun x => (h, endMarks x))) = _
  rw [Measure.lintegral_bind (end_kernel_measurable γ).aemeasurable
    (measurable_plainMarked γ hΦ).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hs.raw_area_one] with h hh
  rw [lintegral_map (measurable_plainMarked γ hΦ) (measurable_endPair h)]
  unfold plainEnd
  rw [normalizedArea_at_one hh]
  rfl

theorem samples_lintegral_plain {γ : ℝ} (hs : SubcriticalSetup γ)
    {Φ : State → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ s, Φ s ∂(subcriticalLaw γ : Measure State) =
      ∫⁻ h, plainAll γ Φ h ∂ordinarySphere γ := by
  rw [hs.exact_law, lintegral_map hΦ (measurable_subcriticalState γ)]
  have he : (fun s => Φ (subcriticalState γ s)) =ᵐ[subcriticalSamples γ]
      fun s => plainMarked γ Φ s.1 s.2 := by
    filter_upwards [hs.fresh_marks_distinct] with s hp
    simp only [plainMarked, if_pos hp]
  rw [lintegral_congr_ae he]
  change (∫⁻ s, plainMarked γ Φ s.1 s.2 ∂(ordinarySphere γ).bind
    (fun h => (threeAreaMarks (originalArea γ h)).map fun p => (h, p))) = _
  rw [Measure.lintegral_bind hs.mark_kernel_measurable.aemeasurable
    (measurable_plainMarked γ hΦ).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hs.raw_area_one] with h hh
  haveI : IsProbabilityMeasure (originalArea γ h) := ⟨hh⟩
  have hm : Measurable (fun p => plainMarked γ Φ h p) :=
    (measurable_plainMarked γ hΦ).comp measurable_prodMk_left
  rw [lintegral_map (measurable_plainMarked γ hΦ) measurable_prodMk_left]
  rw [lintegral_threeAreaMarks_reordered _ hm]
  unfold plainAll
  rw [normalizedArea_at_one hh]

end CriticalFK.P65

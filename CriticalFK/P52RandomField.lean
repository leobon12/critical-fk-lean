import CriticalFK.P52Bounds
import CriticalFK.P52Probability

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01 MoT.S03A2 MoT.Anc

theorem randomField_density (H : L2_2) (HC : U2_1_Ceiling)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Window} {X : Ω → Fld U} (hX : Measurable X) (HD : LocGFF U (P.map X))
    (b : Bool) : LocalWeakInProbability P (𝓝[>] (0 : ℝ)) U
      (fun ε ω => densityChoice b ε (X ω)) (fun ω => limitChoice b (X ω)) := by
  haveI : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have ht := localWeak_choice_locGFF H HC HD b
  intro φ hφ
  have hm ε := P47.measurable_integral_measure (measurable_densityChoice U b ε) φ.continuous.measurable
  have hM := P47.measurable_integral_measure (measurable_limitChoice U b) φ.continuous.measurable
  exact ⟨fun ε => ((hm ε).comp hX).aemeasurable, (hM.comp hX).aemeasurable,
    (P47.inMeasure_map_iff hX.aemeasurable hm hM).1 (ht φ hφ).2.2⟩

theorem randomField_derivative (H : L2_2) (HC : U2_1_Ceiling)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Window} {X : Ω → Fld U} (hX : Measurable X) (HD : LocGFF U (P.map X))
    (φ : C(ℂ, ℝ)) (hφ : TestIn U φ) :
    TendstoInMeasure P (fun ε ω => derivativePair (X ω) ε φ) (𝓝[>] 0)
      (fun ω => ∫ z, φ z ∂criticalChaos (X ω)) ∧
    TendstoInMeasure P (fun ε ω => additivePair (X ω) ε φ) (𝓝[>] 0) (fun _ => 0) := by
  have hS : TendstoInMeasure P (fun ε ω => ∫ z, φ z ∂scaledMeasure ε (X ω))
      (𝓝[>] 0) (fun _ => 0) := by
    simpa only [densityChoice, limitChoice, Bool.false_eq_true, ↓reduceIte, integral_zero_measure]
      using (randomField_density H HC hX HD false φ hφ).2.2
  have hR : TendstoInMeasure P (fun ε ω => ∫ z, φ z ∂positiveMeasure ε (X ω))
      (𝓝[>] 0) (fun ω => ∫ z, φ z ∂criticalChaos (X ω)) :=
    (randomField_density H HC hX HD true φ hφ).2.2
  have hlocal := ae_of_ae_map hX.aemeasurable (localCircle_locGFF H HC HD)
  constructor
  · apply inMeasure_congr_ae_eventually
      (fun ε => ((P53.measurable_derivativePair U ε φ).comp hX).aemeasurable)
      (Y := fun ε ω => (∫ z, φ z ∂positiveMeasure ε (X ω)) - ∫ z, φ z ∂scaledMeasure ε (X ω))
    · simpa only [sub_zero] using P59.inMeasure_sub hR hS
    · filter_upwards [hlocal] with ω hh
      have he := localCircle_shifted_positive_integral hh.1 hh.2 tendsto_id slowScale_tendsto φ hφ
      filter_upwards [he] with ε he
      change derivativePair (X ω) ε φ =
        (∫ z, φ z ∂densityMeasure U (positiveDensity (X ω) ε (slowScale ε))) -
          ∫ z, φ z ∂densityMeasure U (fun z => slowScale ε * additiveDensity (X ω) ε z)
      rw [scaled_additive_integral _ _ _ (slowScale_nonneg _) φ hφ]
      change (∫ z, φ z ∂densityMeasure U (positiveDensity (X ω) ε (slowScale ε))) =
        derivativePair (X ω) ε φ + slowScale ε * additivePair (X ω) ε φ at he
      linarith
  · have ht := P59.inMeasure_mul_vanishing
      (fun ε => ((P47.measurable_integral_measure (measurable_scaledMeasure U ε)
        φ.continuous.measurable).comp hX).aemeasurable)
      hS (tendsto_inv_atTop_zero.comp slowScale_tendsto)
    apply TendstoInMeasure.congr' _ (Eventually.of_forall fun _ => rfl) ht
    filter_upwards [slowScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with ε he
    exact ae_of_all _ fun ω => by
      dsimp only [scaledMeasure, Function.comp_def]
      rw [scaled_additive_integral _ _ _ (slowScale_nonneg _) φ hφ, ← mul_assoc,
        inv_mul_cancel₀ he.ne', one_mul]

theorem randomField_variation (H : L2_2) (HC : U2_1_Ceiling)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Window} {X : Ω → Fld U} (hX : Measurable X) (HD : LocGFF U (P.map X))
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) :
    TendstoInMeasure P (fun ε ω => negativePair (X ω) ε K) (𝓝[>] 0) (fun _ => 0) ∧
    TightAtZero P (fun ε ω => variationPair (X ω) ε K) := by
  obtain ⟨φ, hφ1, hφc, hφU, hφr⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK U.isOpen hKU
  have hφ : TestIn U φ := ⟨hφc, hφU⟩
  have hS : TendstoInMeasure P (fun ε ω => ∫ z, φ z ∂scaledMeasure ε (X ω))
      (𝓝[>] 0) (fun _ => 0) := by
    simpa only [densityChoice, limitChoice, Bool.false_eq_true, ↓reduceIte, integral_zero_measure]
      using (randomField_density H HC hX HD false φ hφ).2.2
  have hR : TendstoInMeasure P (fun ε ω => ∫ z, φ z ∂positiveMeasure ε (X ω))
      (𝓝[>] 0) (fun ω => ∫ z, φ z ∂criticalChaos (X ω)) :=
    (randomField_density H HC hX HD true φ hφ).2.2
  have hb := (ae_of_ae_map hX.aemeasurable (localCircle_locGFF H HC HD)).mono
    fun ω hh => localCircle_mass_bounds hh.1 hh.2 hK hKU φ hφ (fun z => (hφr z).1) hφ1
  constructor
  · apply inMeasure_dom_ae_eventually
      (fun ε => ((measurable_negativePair U ε K).comp hX).aemeasurable) hS
    exact hb.mono fun ω hh => hh.mono fun ε he => by
      dsimp only [Function.comp_def]
      rw [abs_of_nonneg (negativePair_nonneg _ _ _)]
      exact he.1.trans (le_abs_self _)
  · apply tight_dom_ae_eventually (fun ε => (measurable_variationPair U ε K).comp hX)
      (fun ε => ((P47.measurable_integral_measure (measurable_positiveMeasure U ε)
        φ.continuous.measurable).comp hX).add
          ((P47.measurable_integral_measure (measurable_scaledMeasure U ε)
            φ.continuous.measurable).comp hX))
      ((P47.measurable_integral_measure (P47.measurable_criticalChaos U)
        φ.continuous.measurable).comp hX)
    · simpa only [add_zero, Function.comp_def, Pi.add_def] using P59.inMeasure_add hR hS
    · exact hb.mono fun ω hh => hh.mono fun ε he => by
        dsimp only [Function.comp_def, Pi.add_apply]
        rw [abs_of_nonneg (variationPair_nonneg _ _ _)]
        exact he.2

#print axioms randomField_derivative
#print axioms randomField_variation
end CriticalFK.P52

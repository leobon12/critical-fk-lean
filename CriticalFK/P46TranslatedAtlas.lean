import CriticalFK.P46ChartMetrics
import CriticalFK.P46TranslatedSamples
import CriticalFK.P46MetricAtlas
import IGBlueprint.Lib.AeFactor

/-! Simultaneous metric atlases and the final sphere readout on translated samples. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P46
open S01 S02 ST2 P02

def normalizeTranslated (n : ℕ) (xp : (ShapeSample × ℝ) × (Fin (3 + n) → ℂ)) :
    State × (Fin n → Sphere) := normalizeSamples n (untranslateSamples xp)

theorem measurable_normalizeTranslated (n : ℕ) : Measurable (normalizeTranslated n) :=
  (measurable_normalizeSamples n).comp (measurable_untranslateSamples (3 + n))

theorem normalizeTranslated_law (h6 : S01.P2_6) {q : ℝ → ℝ}
    (hq : SmoothTranslationDensity q) (n : ℕ) :
    (translatedFiniteLaw q (3 + n)).map (normalizeTranslated n) = stateAndFiniteMarks n := by
  change (translatedFiniteLaw q (3 + n)).map (normalizeSamples n ∘ untranslateSamples) = _
  rw [← Measure.map_map (measurable_normalizeSamples n)
    (measurable_untranslateSamples (3 + n)), translatedFiniteLaw_untranslate h6 hq,
    normalizeSamples_law h6]

theorem translatedFiniteLaw_probability (h6 : S01.P2_6) {q : ℝ → ℝ}
    (hq : SmoothTranslationDensity q) (k : ℕ) : IsProbabilityMeasure (translatedFiniteLaw q k) := by
  apply (Measure.isProbabilityMeasure_map_iff (measurable_untranslateSamples k).aemeasurable).mp
  rw [translatedFiniteLaw_untranslate h6 hq]
  infer_instance

theorem rawSampleLaw_avoid_ends (h6 : S01.P2_6) (n : ℕ) :
    ∀ᵐ x ∂rawSampleLaw (3 + n), ∀ i, x.2 i ≠ pt 0 ∧ x.2 i ≠ pole := by
  apply ae_all_iff.mpr
  intro i
  let t : Fin 3 → Fin (3 + n) := fun j => Equiv.swap 0 i (Fin.castAdd n j)
  have ht : Function.Injective t := (Equiv.swap 0 i).injective.comp (Fin.castAdd_injective 3 n)
  have h := h6.2.2.2.1
  rw [← rawSampleLaw_three h6, ← rawSampleLaw_subtuple t ht] at h
  have he := ae_of_ae_map
    (measurable_fst.prodMk (Measurable.of_eval fun j =>
      (measurable_pi_apply (t j)).comp measurable_snd)).aemeasurable h
  filter_upwards [he] with x hx
  have h0 : Fin.castAdd n (0 : Fin 3) = (0 : Fin (3 + n)) := rfl
  simpa [t, h0] using hx.2 0

theorem translated_samples_good (h6 : S01.P2_6) (h9 : S01.P2_9)
    {q : ℝ → ℝ} (hq : SmoothTranslationDensity q) (n : ℕ) :
    ∀ᵐ xp ∂translatedFiniteLaw q (3 + n),
      Function.Injective (untranslateSamples xp).2 ∧
      Function.Injective xp.2 ∧ ∀ i, xp.2 i ≠ 0 := by
  filter_upwards [translatedFiniteLaw_ae_raw h6 hq (3 + n) (rawSampleLaw_distinct h6 h9 n),
    translatedFiniteLaw_ae_raw h6 hq (3 + n) (rawSampleLaw_avoid_ends h6 n)] with xp hd he
  refine ⟨hd, fun i j hij => hd (by simp only [untranslateSamples, hij]), ?_⟩
  intro i hi
  apply (he i).1
  simp only [untranslateSamples, hi, mul_zero]

theorem normalizeTranslated_field {n : ℕ}
    (xp : (ShapeSample × ℝ) × (Fin (3 + n) → ℂ))
    (hp : Function.Injective (untranslateSamples xp).2)
    (t : Fin 3 → Fin (3 + n)) (ht : Function.Injective t) :
    recoordinate 2 (normalizeTranslated n xp).1.1
      (sampledChart (normalizeTranslated n xp).2 t) = translatedMarkedField t xp :=
  (normalizeSamples_field _ hp t ht).trans (translatedMarkedField_eq t xp (hp.comp ht)).symm

theorem normalizeTranslated_tracked {n : ℕ}
    (xp : (ShapeSample × ℝ) × (Fin (3 + n) → ℂ))
    (hp : Function.Injective (untranslateSamples xp).2) (i : Fin (3 + n)) :
    finiteChart (Fin.castAdd n) xp.2 (trackedPoint (normalizeTranslated n xp).2 i) = pt (xp.2 i) := by
  have hpoint (j : Fin (3 + n)) : pt (xp.2 j) = dilation xp.1.2 ((untranslateSamples xp).2 j) := by
    rw [untranslateSamples, dilation_pt, P51.translate_inverse]
  unfold finiteChart
  simp_rw [hpoint]
  rw [normalizingMap_comp (dilation xp.1.2) (dilation_mobius xp.1.2)
    (p := fun j => (untranslateSamples xp).2 (Fin.castAdd n j))
    (hp.comp (Fin.castAdd_injective 3 n))]
  change dilation xp.1.2 (normalizingMap _ (trackedPoint (normalizeSamples n (untranslateSamples xp)).2 i)) = _
  rw [normalizeSamples_tracked _ (hp.comp (Fin.castAdd_injective 3 n)), Homeomorph.apply_symm_apply]

theorem normalizeTranslated_chart {n : ℕ}
    (xp : (ShapeSample × ℝ) × (Fin (3 + n) → ℂ))
    (hp : Function.Injective (untranslateSamples xp).2)
    (t : Fin 3 → Fin (3 + n)) (ht : Function.Injective t) :
    (sampledChart (normalizeTranslated n xp).2 t).trans (finiteChart (Fin.castAdd n) xp.2) =
      finiteChart t xp.2 := by
  have hpoint (j : Fin (3 + n)) : pt (xp.2 j) = dilation xp.1.2 ((untranslateSamples xp).2 j) := by
    rw [untranslateSamples, dilation_pt, P51.translate_inverse]
  unfold finiteChart
  simp_rw [hpoint]
  rw [normalizingMap_comp (dilation xp.1.2) (dilation_mobius xp.1.2)
    (p := fun j => (untranslateSamples xp).2 (Fin.castAdd n j))
    (hp.comp (Fin.castAdd_injective 3 n)),
    normalizingMap_comp (dilation xp.1.2) (dilation_mobius xp.1.2)
      (p := fun j => (untranslateSamples xp).2 (t j)) (hp.comp ht)]
  ext z
  apply congrArg (dilation xp.1.2)
  exact congrArg (fun f : Sphere ≃ₜ Sphere => f z) (normalizeSamples_chart _ hp t ht)

theorem translated_atlases (h6 : S01.P2_6) (h9 : S01.P2_9) (h10 : S02.L2_10)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D)
    {q : ℝ → ℝ} (hq : SmoothTranslationDensity q) (n : ℕ) :
    ∀ᵐ xp ∂translatedFiniteLaw q (3 + n), ∀ t : Fin 3 → Fin (3 + n),
      Function.Injective t → InternalAtlas (localMetric ξ D) (translatedMarkedField t xp) sampledPlaneWindow := by
  have h := all_sampled_internalization h6 h9 h10 ξ D hD n
  rw [← normalizeTranslated_law h6 hq n] at h
  filter_upwards [ae_of_ae_map (measurable_normalizeTranslated n).aemeasurable h,
    translated_samples_good h6 h9 hq n] with xp hx hp
  intro t ht
  have he := normalizeTranslated_field xp hp.1 t ht
  have hsf : sampledField t (normalizeTranslated n xp) =
      restrictField sampledPlaneWindow (localField 2 (translatedMarkedField t xp)) :=
    congrArg (fun H => restrictField sampledPlaneWindow (localField 2 H)) he
  refine ⟨?_, fun V hVO x y => ?_⟩
  · simpa only [hsf] using (hx t ht).1
  · simpa only [hsf, he] using (hx t ht).2 V hVO x y

end CriticalFK.P46

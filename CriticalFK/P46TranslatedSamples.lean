import CriticalFK.P46RawSamples
import CriticalFK.P46Translations

/-! Forgetting the independent translation preserves the common raw sampling law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P46
open S01 ST2

def translatedFiniteLaw (q : ℝ → ℝ) (k : ℕ) :
    Measure ((ShapeSample × ℝ) × (Fin k → ℂ)) :=
  (translatedLaw shapeLaw q).bind (sampleKernel k translatedCriticalArea)

def untranslateSamples {k : ℕ} (xp : (ShapeSample × ℝ) × (Fin k → ℂ)) :
    ShapeSample × (Fin k → Sphere) :=
  (xp.1.1, fun i => pt ((Real.exp (-xp.1.2) : ℂ) * xp.2 i))

theorem measurable_untranslateSamples (k : ℕ) :
    Measurable (untranslateSamples (k := k)) := by
  refine measurable_fst.fst.prodMk (Measurable.of_eval fun i => ?_)
  exact P49.measurable_pt.comp
    ((Complex.measurable_ofReal.comp measurable_fst.snd.neg.exp).mul
      ((measurable_pi_apply i).comp measurable_snd))

theorem translatedFiniteLaw_untranslate (h6 : S01.P2_6)
    {q : ℝ → ℝ} (hq : SmoothTranslationDensity q) (k : ℕ) :
    (translatedFiniteLaw q k).map untranslateSamples = rawSampleLaw k := by
  haveI := P51.smoothDensity_probability hq
  have hproj : (translatedLaw shapeLaw q).map Prod.fst = shapeLaw := by
    simp [translatedLaw, Measure.map_fst_prod]
  have he : ∀ᵐ x ∂translatedLaw shapeLaw q,
      (sampleKernel k translatedCriticalArea x).map untranslateSamples =
        sampleKernel k rawArea x.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (P54.criticalCylinderState_area_of_limit h6)] with x hx
    let g : ℂ → Sphere := fun z => pt ((Real.exp (-x.2) : ℂ) * z)
    have hg : Measurable g := P49.measurable_pt.comp (measurable_const.mul measurable_id)
    have hs : Measurable (fun z : ℂ => (Real.exp x.2 : ℂ) * z) :=
      measurable_const.mul measurable_id
    have ha : rawArea x.1 = (translatedCriticalArea x).map g := by
      change ((criticalCylinderState x.1).2 : Measure Sphere) = _
      rw [hx, translatedCriticalArea, translateArea,
        Measure.map_map hg hs]
      congr 1
      funext z
      dsimp only [Function.comp_def, g]
      congr 1
      simpa only [neg_neg] using (P51.translate_inverse (-x.2) z).symm
    haveI : IsFiniteMeasure (translatedCriticalArea x) :=
      ⟨(P51.translatedCriticalArea_le_one x).trans_lt ENNReal.one_lt_top⟩
    have hp : Measurable (fun p : Fin k → ℂ => fun i => g (p i)) :=
      Measurable.of_eval fun i => hg.comp (measurable_pi_apply i)
    simp only [sampleKernel]
    rw [Measure.map_map (measurable_untranslateSamples k) measurable_prodMk_left,
      ha, ← iidSamples_map (translatedCriticalArea x) g hg k,
      Measure.map_map measurable_prodMk_left hp]
    rfl
  rw [translatedFiniteLaw, map_bind_measurable _ _
    (P51.sampleKernel_measurable k).aemeasurable _ (measurable_untranslateSamples k)]
  calc
    _ = (translatedLaw shapeLaw q).bind (fun x => sampleKernel k rawArea x.1) :=
      Measure.bind_congr_right he
    _ = rawSampleLaw k := by
      rw [← bind_map_measurable _ Prod.fst measurable_fst.aemeasurable _
        (measurable_rawKernel k), hproj]
      rfl

theorem translatedFiniteLaw_ae_raw (h6 : S01.P2_6)
    {q : ℝ → ℝ} (hq : SmoothTranslationDensity q) (k : ℕ)
    {E : ShapeSample × (Fin k → Sphere) → Prop}
    (hE : ∀ᵐ xp ∂rawSampleLaw k, E xp) :
    ∀ᵐ xp ∂translatedFiniteLaw q k, E (untranslateSamples xp) := by
  rw [← translatedFiniteLaw_untranslate h6 hq k] at hE
  exact ae_of_ae_map (measurable_untranslateSamples k).aemeasurable hE

def translatedMarkedField {k : ℕ} (t : Fin 3 → Fin k)
    (xp : (ShapeSample × ℝ) × (Fin k → ℂ)) : HMinusOne :=
  recoordinate 2 (recoordinate 2 (criticalCylinderState xp.1.1).1 (dilation (-xp.1.2)))
    (normalizingMap (fun i => pt (xp.2 (t i))))

theorem translatedMarkedField_eq {k : ℕ} (t : Fin 3 → Fin k)
    (xp : (ShapeSample × ℝ) × (Fin k → ℂ))
    (hp : DistinctMarks (fun i => (untranslateSamples xp).2 (t i))) :
    translatedMarkedField t xp = (rawMarkedState t (untranslateSamples xp)).1 := by
  have he (i : Fin 3) : pt (xp.2 (t i)) =
      dilation xp.1.2 ((untranslateSamples xp).2 (t i)) := by
    rw [untranslateSamples, dilation_pt, P51.translate_inverse]
  unfold translatedMarkedField
  simp_rw [he]
  exact normalized_translation_cancel _ _ _ hp

end CriticalFK.P46

import CriticalFK.P51SeparatedSampling
import CriticalFK.P51TranslatedAreas

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P51
open S01

/-- L2.8: retain the independent translation and one joint observation;
restrict the sampling event without conditioning on its probability. -/
theorem L2_8_of
    (h27 : CriticalFK.S01.L2_7)
    (hD : CriticalFK.S01.U2_5_DerivativeCylinder)
    (hN : CriticalFK.S01.U2_5_NullSets)
    (h21 : CriticalFK.S01.E2_1)
    (h25 : CriticalFK.S01.E2_5)
    (h23 : CriticalFK.S01.E2_3) : CriticalFK.S01.L2_8 := by
  constructor
  · intro q hq k hk m U D V ρ hs hρ
    refine ⟨sampleKernel_measurable k,
      observationSampleLaw_probability (h25.2.2.mono fun ω hω => hω.2.2.1)
        hq k m V ρ (fun j => subset_closure.trans (hs.2.2.1 j).2), ?_⟩
    haveI := smoothDensity_probability hq
    apply separated_sampling_ac (criticalReader hN) 2 (translatedLaw shapeLaw q)
      measurable_translatedCriticalField measurable_translatedCriticalArea
      translatedCriticalArea_le_one (h27.1 q hq).2.2 hk U D V ρ hs hρ
    intro i
    exact translated_area_restrict_ae (P := shapeLaw)
      (Q := volume.withDensity (fun s => ENNReal.ofReal (q s))) h25.1 h25.2.1
      normalizedCylinderArea_le_one (fun h => criticalChaos (chargedCylinder 2 h))
      ((P53.measurable_criticalChaos deletedPlane).comp (P47.measurable_chargedCylinder 2))
      (U i) (hs.1 i).1.measurableSet (critical_translate_area h21 hD)
  · obtain ⟨a, ha, hA⟩ := h27.2
    obtain ⟨b, hb, hB⟩ := h23
    refine ⟨max a b, ⟨lt_max_of_lt_left ha.1, max_lt ha.2 hb.2⟩, ?_⟩
    intro γ hγ q hq k hk m U D V ρ hs hρ
    have hγa : γ ∈ Ioo a 2 := ⟨(le_max_left a b).trans_lt hγ.1, hγ.2⟩
    have hγb : γ ∈ Ioo b 2 := ⟨(le_max_right a b).trans_lt hγ.1, hγ.2⟩
    have hγ0 : γ ∈ Ioo 0 2 :=
      ⟨(Real.sqrt_nonneg 2).trans_lt (ha.1.trans hγa.1), hγ.2⟩
    have hE := hB γ hγb
    haveI := hE.2.2.1
    haveI := smoothDensity_probability hq
    apply separated_sampling_ac (subcriticalReader hγ0) (ST2.QGamma γ)
      (translatedLaw (tiltedShapeLaw γ) q)
      (measurable_translatedField (measurable_cylinderField γ))
      (measurable_translatedArea (measurable_subcriticalArea γ) (subcriticalArea_le_one γ))
      (translatedArea_le_one (subcriticalArea_le_one γ)) (hA γ hγa q hq).2
      hk U D V ρ hs hρ
    intro i
    apply translated_area_restrict_ae (P := tiltedShapeLaw γ)
      (Q := volume.withDensity (fun s => ENNReal.ofReal (q s)))
      (measurable_cylinderField γ) (measurable_subcriticalArea γ) (subcriticalArea_le_one γ)
      (fun h => normalizedChaos γ (chargedCylinder (ST2.QGamma γ) h))
      ((P53.measurable_normalizedChaos γ deletedPlane).comp
        (P47.measurable_chargedCylinder (ST2.QGamma γ))) (U i) (hs.1 i).1.measurableSet
    intro s
    exact (withDensity_absolutelyContinuous shapeLaw (tiltDensity γ)).ae_le
      (subcritical_translate_area hγ0
        (hE.2.2.2.2.2.mono fun ω hω => hω.2.2.2) s)

#print axioms L2_8_of

end CriticalFK.P51

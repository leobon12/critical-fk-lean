import CriticalFK.P1917Event
import CriticalFK.P1917Back
import CriticalFK.P1917Mean

/-! P1917: `P1874.Gap4`. The marks are drawn again; for almost all places and fields the new marks are off the large disk with
positive probability, and in their chart the event at the place has the same conditional probability. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1917
open I01 P567 P1874

theorem spread (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h6 : S10.P6_1) (hw : S43.WholePlane) (hm : S43.WholePlaneMobius)
    {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (ξ : ℝ) (hr : Redraw x ξ) : Spread x ξ := by
  intro t c ht _ hc
  have : IsProbabilityMeasure x.law := hx.2.1
  have hfin : IsFiniteMeasure (ordinaryFieldLaw x) := P513.fieldLaw_finite x hx.2.2.2.1
  have : IsFiniteMeasure (fieldLaw x) := by unfold fieldLaw; infer_instance
  obtain ⟨m, hmk, hfar, hrm, hrac, hker⟩ := hr
  obtain ⟨G, hGm, hG, hA⟩ := event_borel hC h9 h6 hw hm hx ht
  have hr1 : AEMeasurable (fun s : FieldPair × (ℂ × ℂ) => redrawn s.2 s.1) (fieldLaw x ⊗ₘ m) := hrm.fst
  have hr2 : (fieldLaw x ⊗ₘ m).map (fun s => redrawn s.2 s.1) ≪ fieldLaw x := by
    have h1 := hrac.map measurable_fst
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hrm, ← Measure.fst, Measure.fst_compProd] at h1
    exact h1
  have hne : ∀ᵐ p ∂spots.prod (fieldLaw x), p.1.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_fst (μ := spots) (ν := fieldLaw x)).ae nonzero_ae
  have hG' : ∀ᵐ p ∂spots.prod (fieldLaw x), p ∈ G := by
    refine (Measure.measure_prod_null hGm.compl).2 ?_
    filter_upwards [nonzero_ae] with y hy
    exact hG y hy
  have hpos : ∀ᵐ p ∂spots.prod (fieldLaw x), m p.2 {u | (p.1, u) ∈ offMarks t} ≠ 0 := by
    filter_upwards [hne, (Measure.quasiMeasurePreserving_snd (μ := spots) (ν := fieldLaw x)).ae hfar] with p h1 h2
    obtain ⟨R, hR⟩ := off_of_far (t := t) h1
    exact ((h2 R).trans_le (measure_mono fun u hu => hR u hu.1 hu.2.1 hu.2.2)).ne'
  obtain ⟨c', hc', H⟩ := spread_mean hr1 hr2 back_measurable (offMarks_measurable t) (S := freePlaces t) (fun _ _ h => free_back ht h)
    (fun y u h N hN h0 => back_null h.2.1 hN h0) hpos hc
  refine ⟨c', hc', fun i E hE hcE => ?_⟩
  obtain ⟨A, hAm, hAE⟩ := hA E hE
  have ha := chance_aemeasurable ξ hG' i hAm hAE
  have hh : ∀ᵐ y ∂spots, walledHit x ξ t i E y = ∫⁻ F, chance x ξ t i E (y, F) ∂fieldLaw x := by
    filter_upwards [nonzero_ae] with y hy
    exact hit_eq ξ hx i hAm hAE (hG y hy)
  have a3 : (spots.restrict (freePlaces t)).prod (fieldLaw x) ≪ spots.prod (fieldLaw x) :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).prod Measure.AbsolutelyContinuous.rfl
  rw [lintegral_congr_ae hh, ← lintegral_prod _ ha] at hcE
  rw [lintegral_congr_ae (ae_restrict_of_ae hh), ← lintegral_prod _ (ha.mono_ac a3)]
  refine H _ ha (chance_le x ξ t i E) ?_ hcE
  filter_upwards [hker hfin i, ae_of_ae_map hr1 (hr2.ae_le (mono_ae ξ hx i))] with s h1 h2 y hy
  exact chance_back ξ ht i hE h1.1 h1.2 h2 hy.1

theorem Gap4_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1)
    (hw : CriticalFK.S43.WholePlane) (hm : CriticalFK.S43.WholePlaneMobius) : CriticalFK.P1874.Gap4 :=
  fun _ _ _ x ξ hr _ => spread hC h9 h6 hw hm x.property.1 ξ hr

end CriticalFK.P1917
#print axioms CriticalFK.P1917.Gap4_of

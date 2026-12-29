import CriticalFK.P565Fields
import CriticalFK.P701FieldsLaw
import CriticalFK.P705Null
import CriticalFK.P545Read

/-! P1466: the auxiliary field of an ordinary extraction (with the colours) has no other null sets than those of its own law. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1466
open I01

theorem auxiliary_ac (hC : S02.CLE4SphereLaw) (hU : S10.U6_1b) {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) :
    ((ordinaryFieldLaw x).map (ordinaryFields x)).map Prod.snd ≪ S10.auxiliaryLaw := by
  have hK := P513.FieldCompanionExtension_of hC hU
  have := hx.2.1
  have := hK.1
  have : IsProbabilityMeasure S10.auxiliaryLaw := S10.auxiliaryLaw_spec.1
  have hl := hx.2.2.2.1
  have ht := P513.measurable_ordinaryFieldTarget x hl
  have hb : plainOrdinaryFieldLaw x = x.law ⊗ₘ fieldCompanionKernel.comap (ordinaryFieldTarget x) ht :=
    P513.bind_eq_compProd _ (fieldCompanionKernel.comap (ordinaryFieldTarget x) ht)
  have hJ : Measurable fun s : OrdinaryFieldSample Ω => s.2.1 := measurable_snd.fst
  -- the plain field
  have h1 : (plainOrdinaryFieldLaw x).map (fun s => s.2.1) ≪ S10.auxiliaryLaw := by
    have ha := (P565.ordinary_target_ac x hl hx.2.2.2.2.1 hx.2.2.2.2.2.1 (P513.normalized_law hC)).compProd_left
      fieldCompanionKernel
    have h2 := P565.map_compProd_comap x.law fieldCompanionKernel (ordinaryFieldTarget x) ht
    rw [← h2, ← hb] at ha
    have hm : Measurable fun p : (ST2.State × ST3.LoopCollection) × S10.WallSample => p.2.1 := measurable_snd.fst
    have h3 := ha.map hm
    rw [Measure.map_map hm (ht.prodMap measurable_id)] at h3
    refine h3.trans (Eq.absolutelyContinuous ?_)
    have h4 := congrArg (Measure.map Prod.snd) (P701.companion_pair hU hK)
    rw [Measure.map_map measurable_snd (measurable_fst.fst.prodMk measurable_snd.fst), ← Measure.snd, Measure.snd_prod] at h4
    exact h4
  -- the colours
  have hcol : Measurable fun s : OrdinaryFieldSample Ω =>
      (s.1,paintSample (S16.prescribedNormalization (x.limit s.1).1.2) (x.limit s.1) s.2) := by
    have := (P589.Colours.paintSample_measurable .marks).comp
      (f := fun s : OrdinaryFieldSample Ω => (x.limit s.1,s.2)) ((hl.comp measurable_fst).prodMk measurable_snd)
    simp only [Function.comp_def, P705.gaugeMap_marks] at this
    exact measurable_fst.prodMk this
  have h0 : Measurable fun J : S10.AuxiliaryField => ((0 : PlaneField),J) := measurable_const.prodMk measurable_id
  have h5 : (plainOrdinaryFieldLaw x).map (fun s => ((0 : PlaneField),s.2.1)) ≪
      (Measure.dirac (0 : PlaneField)).prod S10.auxiliaryLaw := by
    have h := h1.map h0
    rw [Measure.map_map h0 hJ] at h
    rw [Measure.dirac_prod]
    exact h
  have h6 := P705.painted_ac (h := fun _ : Ω => (0 : PlaneField)) (m := Measure.dirac 0)
    (f := fun s : OrdinaryFieldSample Ω =>
      paintSample (S16.prescribedNormalization (x.limit s.1).1.2) (x.limit s.1) s.2)
    (fun s => P705.paintSample_cases _ _ _) (h0.comp hJ).aemeasurable
    (h0.comp (hJ.comp hcol)).aemeasurable h5
  have hm7 : Measurable fun s : OrdinaryFieldSample Ω => ((0 : PlaneField),
      (paintSample (S16.prescribedNormalization (x.limit s.1).1.2) (x.limit s.1) s.2).1) := h0.comp (hJ.comp hcol)
  have h7 := h6.map measurable_snd
  rw [Measure.map_map measurable_snd hm7, ← Measure.snd, Measure.snd_prod] at h7
  rw [Measure.map_map measurable_snd (P545.ordinaryFields_measurable hx), ordinaryFieldLaw,
    Measure.map_map (measurable_snd.comp (P545.ordinaryFields_measurable hx)) hcol]
  exact h7

end CriticalFK.P1466

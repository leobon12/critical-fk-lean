import CriticalFK.P51CylinderCovariance
import CriticalFK.P51RandomMeasures
import CriticalFK.P51RestrictedLaw

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P51
open S01

theorem measurable_cylinderField (γ : ℝ) : Measurable (cylinderField γ) := by
  apply LQGMetric.measurable_distOn_iff.mpr
  intro φ
  simp only [cylinderField, Lib.N25_2Pin.shift_apply]
  exact ((LQGMetric.measurable_distOn_apply φ).comp
    (P47.measurable_cylinderShape (drift γ))).add
    (((P47.measurable_L_gamma γ).ennreal_toReal.log.neg.div_const γ).mul_const _)

theorem measurable_subcriticalArea (γ : ℝ) : Measurable (subcriticalNormalizedArea γ) := by
  apply Measure.measurable_measure.mpr
  intro s hs
  simp only [subcriticalNormalizedArea, Measure.smul_apply, smul_eq_mul]
  exact (P47.measurable_L_gamma γ).inv.mul
    ((Measure.measurable_coe hs).comp (P47.measurable_shapeMeasure γ (drift γ)))

theorem subcriticalArea_le_one (γ : ℝ) (ω : ShapeSample) :
    subcriticalNormalizedArea γ ω univ ≤ 1 := by
  haveI : IsZeroOrProbabilityMeasure (subcriticalNormalizedArea γ ω) := by
    change IsZeroOrProbabilityMeasure
      ((shapeMeasure γ (drift γ) ω univ)⁻¹ • shapeMeasure γ (drift γ) ω)
    infer_instance
  rcases eq_zero_or_isProbabilityMeasure (subcriticalNormalizedArea γ ω) with h | h
  · simp [h]
  · letI := h
    simp

theorem cylinderField_locGFF (γ : ℝ) :
    MoT.Anc.LocGFF deletedPlane (shapeLaw.map (cylinderField γ)) :=
  shift_locGFF (P47.measurable_cylinderShape (drift γ))
    ((P47.measurable_L_gamma γ).ennreal_toReal.log.neg.div_const γ)
    (cylinderShape_locGFF (drift γ))

theorem subcritical_translate_area {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    (harea : ∀ᵐ ω ∂shapeLaw,
      cylinderChaos γ (cylinderField γ ω) = subcriticalNormalizedArea γ ω) (s : ℝ) :
    ∀ᵐ ω ∂shapeLaw,
      normalizedChaos γ (chargedCylinder (ST2.QGamma γ)
        (translateCylinder s (cylinderField γ ω))) =
        translateArea s (subcriticalNormalizedArea γ ω) := by
  have hm := (P47.measurable_chargedCylinder (ST2.QGamma γ)).comp
    (measurable_cylinderField γ)
  haveI : IsProbabilityMeasure (shapeLaw.map (cylinderField γ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_cylinderField γ).aemeasurable).2 inferInstance
  have H := charge_locGFF (ST2.QGamma γ) (cylinderField_locGFF γ)
  rw [Measure.map_map (P47.measurable_chargedCylinder (ST2.QGamma γ))
    (measurable_cylinderField γ)] at H
  filter_upwards [harea, ae_of_ae_map hm.aemeasurable (MoT.S03A9A.area_good hγ H)] with ω hω hh
  have he := P53.normalizedChaos_map_conf (confOnto_translate s) hγ hh
  dsimp only [Function.comp_apply] at he
  rw [charged_translate] at he
  change Measure.map _ _ = cylinderChaos γ (cylinderField γ ω) at he
  rw [hω] at he
  exact map_translate_inverse s _ _ he

theorem measurable_translatedField {h : ShapeSample → CylinderField} (hm : Measurable h) :
    Measurable (fun x : ShapeSample × ℝ => translateCylinder x.2 (h x.1)) := by
  have hp : Measurable (fun x : ShapeSample × ℝ => (h x.1, x.2)) :=
    (hm.comp measurable_fst).prodMk measurable_snd
  change Measurable ((fun p : CylinderField × ℝ => translateCylinder p.2 p.1) ∘
    (fun x : ShapeSample × ℝ => (h x.1, x.2)))
  exact P50.measurable_translate.comp hp

/-- Equality on a fixed patch is measurable, so fixed-translation identities
can be integrated without taking an uncountable intersection of null sets. -/
theorem translated_area_restrict_ae {P : Measure ShapeSample} [SFinite P]
    {Q : Measure ℝ} [SFinite Q] {h : ShapeSample → CylinderField} (hh : Measurable h)
    {M : ShapeSample → Measure ℂ} (hm : Measurable M) (h1 : ∀ ω, M ω univ ≤ 1)
    (R : CylinderField → Measure ℂ) (hR : Measurable R) (K : Set ℂ) (hK : MeasurableSet K)
    (he : ∀ s, ∀ᵐ ω ∂P, R (translateCylinder s (h ω)) = translateArea s (M ω)) :
    ∀ᵐ x ∂P.prod Q, (translateArea x.2 (M x.1)).restrict K =
      (R (translateCylinder x.2 (h x.1))).restrict K := by
  haveI : ∀ x : ShapeSample × ℝ, IsFiniteMeasure (translateArea x.2 (M x.1)) :=
    fun x => ⟨(translatedArea_le_one h1 x).trans_lt ENNReal.one_lt_top⟩
  haveI : ∀ x : ShapeSample × ℝ, IsFiniteMeasure ((translateArea x.2 (M x.1)).restrict K) :=
    fun x => inferInstance
  refine ae_eq_prod_of_fibers
    (M := fun x => (translateArea x.2 (M x.1)).restrict K)
    (N := fun x => (R (translateCylinder x.2 (h x.1))).restrict K) ?_ ?_ ?_
  · exact (measurable_restrict_measure hK).comp (measurable_translatedArea hm h1)
  · exact (measurable_restrict_measure hK).comp (hR.comp (measurable_translatedField hh))
  · intro s
    exact (he s).mono fun ω hω => congrArg (fun μ : Measure ℂ => μ.restrict K) hω.symm

end CriticalFK.P51

import CriticalFK.P47LocalConvergence
import CriticalFK.P47Measurability
import MoT.S08KC

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P47
open S01 MoT.S03A2 MoT.Anc

theorem continuousOn_lognorm :
    ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points deletedPlane) :=
  continuous_norm.continuousOn.log fun z hz =>
    norm_ne_zero_iff.mpr (MoT.S08K.mem_del.1 hz)

theorem measurable_lateralField : Measurable lateralField :=
  (Lib.N2_3R.measurable_restrictField le_top).comp measurable_snd.snd

theorem measurable_chargedCylinder (q : ℝ) : Measurable (chargedCylinder q) := by
  apply LQGMetric.measurable_distOn_iff.mpr
  intro φ
  exact (LQGMetric.measurable_distOn_apply φ).sub_const _

theorem measurable_lateralCritical : Measurable lateralCritical :=
  (measurable_criticalChaos _).comp ((measurable_chargedCylinder 2).comp measurable_lateralField)

theorem measurable_shapeMeasure (γ a : ℝ) : Measurable (shapeMeasure γ a) :=
  (measurable_normalizedChaos γ _).comp
    ((measurable_chargedCylinder (ST2.QGamma γ)).comp (measurable_cylinderShape a))

theorem measurable_L_gamma (γ : ℝ) : Measurable (L_gamma γ) :=
  (Measure.measurable_coe MeasurableSet.univ).comp (measurable_shapeMeasure γ (drift γ))

theorem lateralField_locGFF : LocGFF deletedPlane (shapeLaw.map lateralField) := by
  have he : shapeLaw.map (fun ω : ShapeSample => ω.2.2) = lateralLaw := by
    change (vectorWiener.prod (vectorWiener.prod lateralLaw)).map (Prod.snd ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_snd measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_snd_prod, measure_univ, one_smul]
  have he' : shapeLaw.map lateralField = lateralLaw.map (restrictField deletedPlane) := by
    rw [← he, Measure.map_map (Lib.N2_3R.measurable_restrictField le_top) measurable_snd.snd]
    rfl
  rw [he']
  exact MoT.S08K.lat_loc

theorem chargedCylinder_eq_add (q : ℝ) (h : CylinderField) :
    chargedCylinder q h = h + regular deletedPlane (fun z => -(q * Real.log ‖z‖)) := by
  have hi : LocallyIntegrableOn (fun z : ℂ => q * Real.log ‖z‖) (points deletedPlane) :=
    MoT.S03S2.loc_cont (continuousOn_const.mul continuousOn_lognorm)
  rw [MoT.S03S2.reg_neg hi]
  rfl

theorem charged_lateral_locGFF (q : ℝ) :
    LocGFF deletedPlane (shapeLaw.map (fun ω => chargedCylinder q (lateralField ω))) := by
  simp only [chargedCylinder_eq_add]
  exact MoT.S03S2.locGFF_add' measurable_lateralField.aemeasurable
    (fun _ => measurable_const) (fun _ => (continuousOn_const.mul continuousOn_lognorm).neg)
    lateralField_locGFF

theorem lateral_criticalGood (hE : S01.E2_1) :
    ∀ᵐ ω ∂shapeLaw, CriticalGood (chargedCylinder 2 (lateralField ω)) :=
  ae_of_ae_map ((measurable_chargedCylinder 2).comp measurable_lateralField).aemeasurable
    (criticalGood_locGFF hE (charged_lateral_locGFF 2))

theorem lateral_localWeak (hE : S01.E2_1) :
    LocalWeakInProbability shapeLaw (𝓝[<] 2) deletedPlane
      (fun γ ω => normalizedChaos γ (chargedCylinder 2 (lateralField ω))) lateralCritical := by
  let X := fun ω => chargedCylinder 2 (lateralField ω)
  have hm : Measurable X := (measurable_chargedCylinder 2).comp measurable_lateralField
  haveI : IsProbabilityMeasure (shapeLaw.map X) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have H := localWeak_locGFF hE (charged_lateral_locGFF 2)
  intro φ hφ
  have hi γ := measurable_integral_normalizedChaos γ deletedPlane φ.continuous.measurable
  have hI := measurable_integral_measure (measurable_criticalChaos deletedPlane) φ.continuous.measurable
  exact ⟨fun γ => ((hi γ).comp hm).aemeasurable, (hI.comp hm).aemeasurable,
    (inMeasure_map_iff hm.aemeasurable hi hI).1 (H φ hφ).2.2⟩

theorem criticalCylinder_good (hE : S01.E2_1) (hC : S01.U2_2_Coupling) :
    ∀ᵐ ω ∂shapeLaw, GoodChaos deletedPlane (lateralCritical ω) ∧
      GoodChaos deletedPlane (criticalCylinderMeasure ω) := by
  filter_upwards [lateral_criticalGood hE, hC.2.2.1] with ω hg hc
  refine ⟨hg.2.1, ?_⟩
  exact goodChaos_withDensity hg.2.1
    ((continuousOn_const.mul ((hc 0).1.comp_continuousOn continuousOn_lognorm)).rexp)
    (fun _ _ => Real.exp_pos _)

end CriticalFK.P47

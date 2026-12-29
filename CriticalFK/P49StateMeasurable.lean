import CriticalFK.P49RoundSelector
import CriticalFK.P49Sampling
import CriticalFK.P11ProbabilityVersion
import CriticalFK.P47Vague

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P49
open ST2 S01

theorem measurable_shapeMeasure (γ a : ℝ) : Measurable (shapeMeasure γ a) := by
  unfold shapeMeasure cylinderChaos chargedCylinder
  simp only [sub_eq_add_neg]
  exact
    (P47.measurable_normalizedChaos γ deletedPlane).comp
      (MoT.S03S2.meas_add (P47.measurable_cylinderShape a)
        (measurable_const (a := -regular deletedPlane (fun z => QGamma γ * Real.log ‖z‖))))

theorem measurable_L_gamma (γ : ℝ) : Measurable (L_gamma γ) :=
  (Measure.measurable_coe MeasurableSet.univ).comp (measurable_shapeMeasure γ (drift γ))

theorem measurable_cylinderField (γ : ℝ) : Measurable (cylinderField γ) := by
  apply LQGMetric.measurable_distOn_iff.mpr
  intro φ
  simp only [cylinderField, Lib.N25_2Pin.shift_apply]
  exact ((LQGMetric.measurable_distOn_apply φ).comp (P47.measurable_cylinderShape (drift γ))).add
    (((measurable_L_gamma γ).ennreal_toReal.log.neg.div_const γ).mul_const _)

theorem measurable_subcriticalArea (γ : ℝ) :
    Measurable (fun ω => (L_gamma γ ω)⁻¹ • shapeMeasure γ (drift γ) ω) := by
  apply Measure.measurable_measure.mpr
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul]
  exact (measurable_L_gamma γ).inv.mul
    ((Measure.measurable_coe hs).comp (measurable_shapeMeasure γ (drift γ)))

theorem subcriticalCylinderState_measurable (γ : ℝ) :
    AEMeasurable (subcriticalCylinderState γ) shapeLaw :=
  P11.aemeasurable_state_pair
    ((measurable_roundCylinderScalar (QGamma γ)).comp (measurable_cylinderField γ)).aemeasurable
    ((Measure.measurable_map pt measurable_pt).comp (measurable_subcriticalArea γ)).aemeasurable

theorem criticalCylinderState_measurable_of (h : S01.E2_5) :
    AEMeasurable criticalCylinderState shapeLaw :=
  P11.aemeasurable_state_pair
    ((measurable_roundCylinderScalar 2).comp h.1).aemeasurable
    ((Measure.measurable_map pt measurable_pt).comp h.2.1).aemeasurable

theorem subcriticalCylinderState_area {γ : ℝ} {ω : ShapeSample}
    (hω : positiveFinite (L_gamma γ ω)) :
    ((subcriticalCylinderState γ ω).2 : Measure Sphere) =
      ((L_gamma γ ω)⁻¹ • shapeMeasure γ (drift γ) ω).map pt := by
  have : IsProbabilityMeasure ((L_gamma γ ω)⁻¹ • shapeMeasure γ (drift γ) ω) :=
    ⟨ENNReal.inv_mul_cancel hω.1.ne' hω.2.ne⟩
  apply probabilityVersion_exact
  exact (Measure.isProbabilityMeasure_map_iff measurable_pt.aemeasurable).mpr inferInstance

theorem scalar_representation_clauses (hE : S01.E2_5) (hL : S01.U2_1_Lateral)
    (h25 : S01.L2_5) :
    AEMeasurable criticalCylinderState shapeLaw ∧
    (∀ᵐ ω ∂shapeLaw, RoundCylinderRep 2 (criticalCylinderField ω)
      (criticalCylinderState ω).1 ∧
      ((criticalCylinderState ω).2 : Measure Sphere) = (normalizedCylinderArea ω).map pt) ∧
    NearTwo (fun γ => AEMeasurable (subcriticalCylinderState γ) shapeLaw ∧
      ∀ᵐ ω ∂shapeLaw, RoundCylinderRep (QGamma γ) (cylinderField γ ω)
        (subcriticalCylinderState γ ω).1 ∧
        ((subcriticalCylinderState γ ω).2 : Measure Sphere) =
          ((L_gamma γ ω)⁻¹ • shapeMeasure γ (drift γ) ω).map pt) := by
  refine ⟨criticalCylinderState_measurable_of hE,
    (critical_round_rep_of hL).and (criticalCylinderState_area_of hE), ?_⟩
  obtain ⟨γ₀, hγ₀, hnear⟩ := h25.2.2.2.2.1
  refine ⟨γ₀, hγ₀, fun γ hγ => ⟨subcriticalCylinderState_measurable γ, ?_⟩⟩
  filter_upwards [subcritical_round_rep_of hL γ, hnear γ hγ] with ω hrep hpos
  exact ⟨hrep, subcriticalCylinderState_area hpos⟩

end CriticalFK.P49

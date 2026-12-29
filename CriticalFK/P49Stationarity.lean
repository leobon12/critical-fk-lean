import CriticalFK.P49CriticalLaw
import CriticalFK.P49ResamplingAlgebra
import CriticalFK.P49DiffuseLaw

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P49
open ST2 S01

theorem cylinderLimitLaw_bind (hE : S01.E2_5) (hP : S01.U2_4_Pullback) :
    cylinderLimitLaw = shapeLaw.bind (fun ω => resampleKernel (criticalCylinderState ω)) := by
  rw [← critical_normalizedLaw_eq hE hP,
    appendThree_map _ _ (measurable_criticalCylinderState hE)]
  have hm : Measurable (fun ω : ShapeSample => chargedMarkKernel ((2 : ℝ), criticalCylinderState ω)) :=
    measurable_chargedMarkKernel.comp (measurable_const.prodMk (measurable_criticalCylinderState hE))
  rw [map_bind_measurable _ hm (measurable_safeNormalize hP)]
  congr 1
  funext ω
  rw [resampleKernel_eq hP]
  change ((threeAreaMarks ((criticalCylinderState ω).2 : Measure Sphere)).map
    (fun p => (((2 : ℝ), criticalCylinderState ω), p))).map safeNormalize = _
  rw [Measure.map_map (measurable_safeNormalize hP) measurable_prodMk_left]
  rfl

theorem cylinderLimitLaw_diffuse (hE : S01.E2_5) (hP : S01.U2_4_Pullback) :
    ∀ᵐ s ∂cylinderLimitLaw, s ∈ diffuseStates := by
  rw [cylinderLimitLaw_bind hE hP]
  apply ae_bind_of_measurable
    ((measurable_resampleKernel hP).comp (measurable_criticalCylinderState hE)).aemeasurable
    measurableSet_diffuseStates
  filter_upwards [criticalCylinderState_diffuse_of hE] with ω hω
  exact resampleKernel_diffuse hP _ hω

theorem cylinderLimitLaw_stationary (hE : S01.E2_5) (hP : S01.U2_4_Pullback) :
    cylinderLimitLaw.bind resampleKernel = cylinderLimitLaw := by
  rw [cylinderLimitLaw_bind hE hP]
  have hm : Measurable (fun ω : ShapeSample => resampleKernel (criticalCylinderState ω)) :=
    (measurable_resampleKernel hP).comp (measurable_criticalCylinderState hE)
  rw [Measure.bind_bind hm.aemeasurable (measurable_resampleKernel hP).aemeasurable]
  apply Measure.bind_congr_right
  filter_upwards [criticalCylinderState_diffuse_of hE] with ω hω
  exact resampleKernel_idempotent hP _ hω

theorem resampledLaw_eq_bind (h : S01.U2_4_Pullback) (P : Law)
    (hd : ∀ᵐ sp ∂stateAndMarks P, DistinctMarks sp.2) :
    resampledLaw P = (P : Measure State).bind resampleKernel := by
  calc
    resampledLaw P = (stateAndMarks P).map safeResample := by
      apply Measure.map_congr
      filter_upwards [hd] with sp hsp
      exact (safeResample_eq hsp).symm
    _ = (P : Measure State).bind resampleKernel :=
      map_bind_measurable _ threeMarkKernel_measurable (measurable_safeResample h)

theorem resamplingInvariant_of_stationary (h : S01.U2_4_Pullback) (P : Law)
    (hD : ∀ᵐ s ∂(P : Measure State), s ∈ diffuseStates)
    (hS : (P : Measure State).bind resampleKernel = (P : Measure State)) :
    ResamplingInvariant P := by
  have hd := stateAndMarks_distinct hD
  refine ⟨threeMarkKernel_measurable, stateAndMarks_probability P, hd, ?_,
    resampledState_aemeasurable hd, (resampledLaw_eq_bind h P hd).trans hS, ?_,
    resampling_area_rule P⟩
  · filter_upwards [hd] with sp hp
    intro i
    rw [← (normalizingMap_spec hp).2 i, Homeomorph.symm_apply_apply]
  · filter_upwards [hd] with sp hp
    exact recoordinate_spec 2 sp.1.1 (normalizingMap sp.2) (normalizingMap_spec hp).1

theorem cylinderLimitLaw_resamplingInvariant
    (hE : S01.E2_5) (hP : S01.U2_4_Pullback) :
    ResamplingInvariant (probabilityVersion cylinderLimitLaw) := by
  apply resamplingInvariant_of_stationary hP
  · rw [probabilityVersion_exact _ (cylinderLimitLaw_probability_of hE)]
    exact cylinderLimitLaw_diffuse hE hP
  · rw [probabilityVersion_exact _ (cylinderLimitLaw_probability_of hE)]
    exact cylinderLimitLaw_stationary hE hP

end CriticalFK.P49

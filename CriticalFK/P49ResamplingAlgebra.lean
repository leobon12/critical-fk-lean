import CriticalFK.P49StateGiry
import CriticalFK.P46CoordinateGroup

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P49
open ST2 S01

local instance ResamplingAlgebraMetric : MetricSpace Sphere := Lib.CurveBorel.sphMetric
local instance ResamplingAlgebraCountable : SecondCountableTopology Sphere :=
  Lib.CurveBorel.sph_secondCountable

theorem threeAreaMarks_map (μ : SphereProbability) (f : Sphere ≃ₜ Sphere) :
    threeAreaMarks ((μ : Measure Sphere).map f) =
      (threeAreaMarks (μ : Measure Sphere)).map (fun p i => f (p i)) := by
  rw [threeAreaMarks_eq_pi, threeAreaMarks_eq_pi]
  exact (Measure.pi_map_pi (fun _ : Fin 3 => f.continuous.measurable.aemeasurable)).symm

theorem normalizingMap_trans {p r : Fin 3 → Sphere}
    (hp : DistinctMarks p) (hr : DistinctMarks r) :
    (normalizingMap (fun i => (normalizingMap p).symm (r i))).trans (normalizingMap p) =
      normalizingMap r := by
  have hq : DistinctMarks (fun i => (normalizingMap p).symm (r i)) :=
    (normalizingMap p).symm.injective.comp hr
  apply normalizingMap_unique hr
  · exact P46.isMobius_trans _ _ (normalizingMap_spec hp).1 (normalizingMap_spec hq).1
  · intro i
    simp only [Homeomorph.trans_apply, (normalizingMap_spec hq).2 i,
      Homeomorph.apply_symm_apply]

theorem reembeddedArea_comp (μ : SphereProbability) (f g : Sphere ≃ₜ Sphere) :
    reembeddedArea g (reembeddedArea f μ) = reembeddedArea (g.trans f) μ := by
  apply Subtype.ext
  change (reembeddedArea g (reembeddedArea f μ) : Measure Sphere) =
    (reembeddedArea (g.trans f) μ : Measure Sphere)
  rw [reembeddedArea_exact, reembeddedArea_exact, reembeddedArea_exact,
    Measure.map_map g.symm.continuous.measurable f.symm.continuous.measurable]
  rfl

theorem resampledState_comp (s : State) {p r : Fin 3 → Sphere}
    (hp : DistinctMarks p) (hr : DistinctMarks r) :
    resampledState (resampledState s p) (fun i => (normalizingMap p).symm (r i)) =
      resampledState s r := by
  have hq : DistinctMarks (fun i => (normalizingMap p).symm (r i)) :=
    (normalizingMap p).symm.injective.comp hr
  unfold resampledState
  congr 1
  · rw [P46.recoordinate_comp _ _ _ (normalizingMap_spec hp).1
      (normalizingMap_spec hq).1, normalizingMap_trans hp hr]
  · rw [reembeddedArea_comp, normalizingMap_trans hp hr]

theorem resampleKernel_resampled (h : S01.U2_4_Pullback) (s : State)
    (hs : ∀ x, (s.2 : Measure Sphere) {x} = 0)
    {p : Fin 3 → Sphere} (hp : DistinctMarks p) :
    resampleKernel (resampledState s p) = resampleKernel s := by
  have hm : Measurable (fun r : Fin 3 → Sphere => safeResample (resampledState s p, r)) :=
    (measurable_safeResample h).comp measurable_prodMk_left
  have hn : Measurable (fun r : Fin 3 → Sphere => fun i => (normalizingMap p).symm (r i)) :=
    Measurable.of_eval fun i =>
      (normalizingMap p).symm.continuous.measurable.comp (measurable_pi_apply i)
  rw [resampleKernel_eq h, resampleKernel_eq h, resampledState_area,
    threeAreaMarks_map, Measure.map_map hm hn]
  apply Measure.map_congr
  filter_upwards [threeAreaMarks_distinct (s.2 : Measure Sphere) hs] with r hr
  change safeResample (resampledState s p, fun i => (normalizingMap p).symm (r i)) =
    safeResample (s, r)
  have hq : DistinctMarks (fun i => (normalizingMap p).symm (r i)) :=
    (normalizingMap p).symm.injective.comp hr
  rw [safeResample_eq hq, safeResample_eq hr]
  exact resampledState_comp s hp hr

theorem resampleKernel_idempotent (h : S01.U2_4_Pullback) (s : State)
    (hs : ∀ x, (s.2 : Measure Sphere) {x} = 0) :
    (resampleKernel s).bind resampleKernel = resampleKernel s := by
  have hm : Measurable (fun p : Fin 3 → Sphere => safeResample (s, p)) :=
    (measurable_safeResample h).comp measurable_prodMk_left
  conv_lhs => rw [resampleKernel_eq h]
  rw [bind_map_measurable _ hm (measurable_resampleKernel h)]
  have he : (fun p => resampleKernel (safeResample (s, p))) =ᵐ[
      threeAreaMarks (s.2 : Measure Sphere)] (fun _ => resampleKernel s) := by
    filter_upwards [threeAreaMarks_distinct (s.2 : Measure Sphere) hs] with p hp
    rw [safeResample_eq hp]
    exact resampleKernel_resampled h s hs hp
  rw [Measure.bind_congr_right he, Measure.bind_const]
  have := threeAreaMarks_probability (s.2 : Measure Sphere)
  simp

end CriticalFK.P49

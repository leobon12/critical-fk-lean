import CriticalFK.P49NormalizeMeasurable
import CriticalFK.P49MappingLaw

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P49
open ST2 S01

theorem measurable_state_pair {A : Type*} [MeasurableSpace A]
    {H : A → HMinusOne} {μ : A → Measure Sphere}
    (hH : Measurable H) (hμ : Measurable μ) :
    Measurable (fun a => (H a, probabilityVersion (μ a)) : A → State) := by
  let := TopologicalSpace.metrizableSpaceMetric Sphere
  let := TopologicalSpace.metrizableSpaceMetric SphereProbability
  change @Measurable A (HMinusOne × SphereProbability) _ (borel _) _
  rw [← @BorelSpace.measurable_eq _ _ _
    (Prod.borelSpace (α := HMinusOne) (β := SphereProbability))]
  exact hH.prodMk (P11.measurable_probabilityVersion.comp hμ)

theorem measurable_subcriticalCylinderState (γ : ℝ) :
    Measurable (subcriticalCylinderState γ) :=
  measurable_state_pair
    ((measurable_roundCylinderScalar (QGamma γ)).comp (measurable_cylinderField γ))
    ((Measure.measurable_map pt measurable_pt).comp (measurable_subcriticalArea γ))

theorem measurable_criticalCylinderState (h : S01.E2_5) :
    Measurable criticalCylinderState :=
  measurable_state_pair ((measurable_roundCylinderScalar 2).comp h.1)
    ((Measure.measurable_map pt measurable_pt).comp h.2.1)

def stateMarkKernel (s : State) : Measure (State × (Fin 3 → Sphere)) :=
  (threeAreaMarks (s.2 : Measure Sphere)).map (fun p => (s, p))

def safeResample (x : State × (Fin 3 → Sphere)) : State := safeNormalize ((2, x.1), x.2)

theorem safeResample_eq {s : State} {p : Fin 3 → Sphere} (hp : DistinctMarks p) :
    safeResample (s, p) = resampledState s p :=
  safeNormalize_eq ⟨by norm_num, hp⟩

theorem measurable_safeResample (h : S01.U2_4_Pullback) : Measurable safeResample :=
  (measurable_safeNormalize h).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

def resampleKernel (s : State) : Measure State := (stateMarkKernel s).map safeResample

theorem measurable_resampleKernel (h : S01.U2_4_Pullback) : Measurable resampleKernel :=
  (Measure.measurable_map safeResample (measurable_safeResample h)).comp threeMarkKernel_measurable

theorem stateMarkKernel_probability (s : State) : IsProbabilityMeasure (stateMarkKernel s) := by
  have := threeAreaMarks_probability (s.2 : Measure Sphere)
  exact (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).mpr inferInstance

theorem resampleKernel_probability (h : S01.U2_4_Pullback) (s : State) :
    IsProbabilityMeasure (resampleKernel s) := by
  have := stateMarkKernel_probability s
  exact (Measure.isProbabilityMeasure_map_iff (measurable_safeResample h).aemeasurable).mpr
    inferInstance

theorem resampleKernel_eq (h : S01.U2_4_Pullback) (s : State) :
    resampleKernel s = (threeAreaMarks (s.2 : Measure Sphere)).map
      (fun p => safeResample (s, p)) := by
  rw [resampleKernel, stateMarkKernel, Measure.map_map
    (measurable_safeResample h) measurable_prodMk_left]
  rfl

end CriticalFK.P49

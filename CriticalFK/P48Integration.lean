import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.CompactOpen

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P48

/-- Joint weak/uniform continuity of integration against a probability measure. -/
theorem continuous_integral_varying {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]
    (ν : A → ProbabilityMeasure B) (hν : Continuous ν)
    (F : A → B →ᵇ ℝ) (hF : Continuous F) :
    Continuous (fun a => ∫ b, F a b ∂(ν a)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  change Tendsto _ (𝓝 a) (𝓝 _)
  have hz : Tendsto (fun x => ∫ b, (F x - F a) b ∂(ν x)) (𝓝 a) (𝓝 0) := by
    apply squeeze_zero_norm (fun x => (F x - F a).norm_integral_le_norm (ν x))
    simpa using ((hF.tendsto a).sub (tendsto_const_nhds (x := F a))).norm
  have hc := ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (F a)).comp hν).tendsto a
  have ht := hz.add hc
  simpa only [Function.comp_def, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
    integral_sub ((F _).integrable _) ((F a).integrable _), sub_add_cancel, zero_add] using ht

/-- A compact sample space turns joint continuity into uniform continuity in the sample. -/
theorem continuous_integral_compact {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [CompactSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]
    (ν : A → ProbabilityMeasure B) (hν : Continuous ν) (f : C(A × B, ℝ)) :
    Continuous (fun a => ∫ b, f (a, b) ∂(ν a)) := by
  exact continuous_integral_varying ν hν
    (fun a => ContinuousMap.isometryEquivBoundedOfCompact B ℝ (f.curry a))
    ((ContinuousMap.isometryEquivBoundedOfCompact B ℝ).continuous.comp f.curry.continuous)

end CriticalFK.P48

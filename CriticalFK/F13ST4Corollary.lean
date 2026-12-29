import CriticalFK.F13FlagMesh
import CriticalFK.F13ST4Samples

/-! Corollary 1.3 for every scale sequence calibrated by Theorem 1.2. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace CriticalFK.F13

local instance st4CorollaryInstance1 : TopologicalSpace GHPspace.{0} := ghpMetric.toUniformSpace.toTopologicalSpace
local instance st4CorollaryInstance2 : MeasurableSpace GHPspace.{0} := ghpMeasurable
local instance st4CorollaryInstance3 : BorelSpace GHPspace.{0} := ghpBorel

theorem CorollaryConvergence_of (hFinite : ST4.FiniteSetup)
    (h6 : S01.P2_6) (h9 : S01.P2_9) (hm : S02.P2_16) :
    ST4.CorollaryConvergence := by
  intro ξ D hD a ha
  have hT := P60.TargetAll_of h6 h9 P02.U2_6_metric_input_of hm ξ D hD
  have hM := hT.1.measurable_metric
  let X (k : ℕ) := finiteSampleRandom hFinite (ST4.size k) (a (ST4.size k))
  let Y := targetSampleRandom (ST4.criticalMetric D) ha.2.1.1
  let v (k : ℕ) (s : (X k).Sample) :=
    toGHPspace (ST4.finiteMM (ST1.representative s.1).1 (a (ST4.size k)))
  let w (s : Y.Sample) := toGHPspace (ST4.sphereMM s.1.2 (ST4.criticalMetric D s.1.1))
  have hv (k : ℕ) : @Measurable _ _ (X k).sampleMeasurable _ (v k) :=
    finiteClass_measurable_core _ _
  have hw : @Measurable _ _ Y.sampleMeasurable _ w := targetClass_measurable_core hM
  have hj : ST3.JointConvergenceWithMesh X Y := by
    change Tendsto (fun k => (finiteSampleRandom hFinite (ST4.size k) (a (ST4.size k))).law)
      atTop (𝓝 (Y.law.map zeroMesh))
    simp only [finiteSampleRandom_law, Y, targetSampleRandom_zero_law]
    exact ha.2.1.2
  have hf (k : ℕ) : ∀ᵐ s ∂((X k).probability : @Measure (X k).Sample (X k).sampleMeasurable),
      MeshRepresents ((X k).value s) (v k s) := by
    apply Filter.Eventually.of_forall
    intro s
    exact finite_meshRepresents hFinite (ST1.representative s.1).1
      (ST1.representative s.1).2 s.2 _ (ha.1.1 _)
  have hl : ∀ᵐ s ∂(Y.probability : @Measure Y.Sample Y.sampleMeasurable),
      LimitRepresents (Y.value s) (w s) :=
    target_limitRepresents (hT.1.completion.mono fun s hs => sphereMetricCode_of_completion hs)
  have hout := toST4Joint_convergesInLaw_core _ _
    (corollary13_inLaw_core X Y v w hv hw hf hl hj)
  have ht : ((ghpJointRandom (Y.map zeroMesh zeroMesh_continuous.measurable) w hw).map
      toST4Joint toST4Joint_measurable_core).law =
      (ST4.targetGHPRandom (ST4.criticalMetric D)).law :=
    targetSampleGHP_law (ST4.criticalMetric D) ha.2.1.1 hM
  change Tendsto _ atTop (𝓝 _) at hout
  rw [ht] at hout
  change Tendsto _ atTop (𝓝 _)
  simpa only [X, v, finiteSampleGHP_law] using hout

end CriticalFK.F13

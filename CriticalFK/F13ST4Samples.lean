import CriticalFK.F13ST4Observables
import CriticalFK.F13ST4Bridge

/-! Explicit sample-space realizations, retaining the same area and loop variables. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace CriticalFK.F13

local instance st4SampleInstance1 : TopologicalSpace GHPspace.{0} := ghpMetric.toUniformSpace.toTopologicalSpace
local instance st4SampleInstance2 : MeasurableSpace GHPspace.{0} := ghpMeasurable
local instance st4SampleInstance3 : BorelSpace GHPspace.{0} := ghpBorel

def finiteSampleRandom (h : ST4.FiniteSetup) (n : ℕ+) (a : ℝ≥0) :
    ST3.RandomElement ST3.JointWithMesh where
  Sample := ST4.Sample n
  sampleMeasurable := inferInstance
  probability := ⟨ST4.sampleMeasure n, (h.1.2.1 n).1⟩
  value := ST4.finiteValue a
  measurable_value := h.2.2 n a

theorem finiteSampleRandom_law (h : ST4.FiniteSetup) (n : ℕ+) (a : ℝ≥0) :
    (finiteSampleRandom h n a).law = (ST4.finiteRandom n a).law := by
  apply Subtype.ext
  exact (ST4.finiteRandom_exact_of h n a).symm

def targetSampleRandom (M : ST2.HMinusOne → ST2.SphereDistance)
    (hm : ST4.TargetMeasurable M) : ST3.RandomElement ST3.JointState where
  Sample := ST4.DecoratedSample
  sampleMeasurable := inferInstance
  probability := ST4.decoratedLaw
  value := fun s => (ST4.targetValue M s).1
  measurable_value := hm.fst

theorem targetSampleRandom_zero_law (M : ST2.HMinusOne → ST2.SphereDistance)
    (hm : ST4.TargetMeasurable M) :
    (targetSampleRandom M hm).law.map zeroMesh = ST4.targetLaw M := by
  apply Subtype.ext
  change ((ST4.decoratedLaw : Measure ST4.DecoratedSample).map
    (fun s => (ST4.targetValue M s).1)).map zeroMesh = _
  rw [Measure.map_map zeroMesh_continuous.measurable hm.fst]
  exact (ST4.realize_law _ _ _ ⟨inferInstance, hm⟩).symm

theorem finiteClass_measurable_core (n : ℕ+) (a : ℝ≥0) :
    Measurable (fun s : ST4.Sample n =>
      toGHPspace (ST4.finiteMM (ST1.representative s.1).1 a)) := by
  have h := finiteClass_measurable n a
  change @Measurable _ _ _ (@borel GHPspace ST4.ghpTopology) _ at h
  rw [st4_ghp_topology_eq] at h
  exact h

theorem targetClass_measurable_core {M : ST2.HMinusOne → ST2.SphereDistance}
    (hm : Measurable M) :
    Measurable (fun s : ST4.DecoratedSample => toGHPspace (ST4.sphereMM s.1.2 (M s.1.1))) := by
  have hf : Measurable (fun s : ST2.State => s.1) := continuous_fst.measurable
  have ha : Measurable (fun s : ST2.State => s.2) := continuous_snd.measurable
  exact sphereClass_measurable_core.comp
    ((ha.comp measurable_fst).prodMk (hm.comp (hf.comp measurable_fst)))

theorem target_limitRepresents {M : ST2.HMinusOne → ST2.SphereDistance}
    (h : ∀ᵐ s ∂(ST4.criticalLaw : Measure ST2.State), SphereMetricCode (M s.1)) :
    ∀ᵐ s ∂(ST4.decoratedLaw : Measure ST4.DecoratedSample),
      LimitRepresents (ST4.targetValue M s).1 (toGHPspace (ST4.sphereMM s.1.2 (M s.1.1))) := by
  have hp : ∀ᵐ s ∂(ST4.decoratedLaw : Measure ST4.DecoratedSample),
      SphereMetricCode (M s.1.1) := by
    apply ae_of_ae_map (μ := (ST4.decoratedLaw : Measure ST4.DecoratedSample))
      (f := Prod.fst) (p := fun s : ST2.State => SphereMetricCode (M s.1))
      measurable_fst.aemeasurable
    rwa [ST4.independentDecoration.1]
  filter_upwards [hp] with s hs
  have hr := representsSphere_embedded (sphereMM_represents s.1.2 _ hs)
  let d : EmbeddedData := ⟨(s.1.2, ST4.fullGraph (M s.1.1)), _, hr⟩
  exact ⟨d, rfl, rfl, embeddedReadout_eq d _ hr⟩

theorem finiteSampleGHP_law (h : ST4.FiniteSetup) (n : ℕ+) (a : ℝ≥0) :
    ((ghpJointRandom (finiteSampleRandom h n a)
      (fun s => toGHPspace (ST4.finiteMM (ST1.representative s.1).1 a))
      (finiteClass_measurable_core n a)).map toST4Joint toST4Joint_measurable_core).law =
      (ST4.finiteGHPRandom n a).law := by
  apply Subtype.ext
  exact (ST4.realize_law _ _ _ ⟨(h.1.2.1 n).1, finiteGHPValue_measurable h.2.2 n a⟩).symm

theorem targetSampleGHP_law (M : ST2.HMinusOne → ST2.SphereDistance)
    (hm : ST4.TargetMeasurable M) (hM : Measurable M) :
    ((ghpJointRandom ((targetSampleRandom M hm).map zeroMesh zeroMesh_continuous.measurable)
      (fun s => toGHPspace (ST4.sphereMM s.1.2 (M s.1.1)))
      (targetClass_measurable_core hM)).map toST4Joint toST4Joint_measurable_core).law =
        (ST4.targetGHPRandom M).law := by
  apply Subtype.ext
  exact (ST4.realize_law (ST4.decoratedLaw : Measure ST4.DecoratedSample)
    (ST4.targetGHPValue M) ST4.defaultGHPJoint
    ⟨inferInstance, targetGHPValue_measurable hM⟩).symm

end CriticalFK.F13

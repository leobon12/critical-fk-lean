import CriticalFK.F13LawEmbedded
import CriticalFK.F13ST4Foundation

open Set Filter Topology TopologicalSpace MeasureTheory

noncomputable section
namespace CriticalFK.F13

local instance : TopologicalSpace GHPspace.{0} := ghpMetric.toUniformSpace.toTopologicalSpace
local instance : MeasurableSpace GHPspace.{0} := ghpMeasurable
local instance : BorelSpace GHPspace.{0} := ghpBorel
local instance : SecondCountableTopology ST3.LoopCollection := ST3.collection_secondCountable

/-- The identity on values, into the topology and sigma algebra used by ST4. -/
def toST4Joint (p : GHPJointData) : ST4.GHPJoint := p

theorem toST4Joint_continuous : Continuous toST4Joint := by
  change @Continuous GHPJointData GHPJointData _
    (@instTopologicalSpaceProd GHPspace.{0} (ST3.AreaMeasure × ST3.LoopCollection)
      ST4.ghpTopology inferInstance) id
  rw [st4_ghp_topology_eq]
  exact continuous_id

theorem toST4Joint_measurable_core : Measurable toST4Joint := toST4Joint_continuous.measurable

/-- The joint-law result uses exactly the GHP topology in the final paper
interfaces, not a second or weaker topology. The map does not change values. -/
theorem toST4Joint_convergesInLaw_core (X : ℕ → ST3.RandomElement GHPJointData)
    (Y : ST3.RandomElement GHPJointData) (h : ST3.ConvergesInLaw X Y) :
    ST3.ConvergesInLaw (fun n => (X n).map toST4Joint toST4Joint_measurable_core)
      (Y.map toST4Joint toST4Joint_measurable_core) := by
  have he (Z : ST3.RandomElement GHPJointData) :
      (Z.map toST4Joint toST4Joint_measurable_core).law = Z.law.map toST4Joint := by
    letI := Z.sampleMeasurable
    apply Subtype.ext
    exact (Measure.map_map toST4Joint_measurable_core Z.measurable_value).symm
  simpa only [ST3.ConvergesInLaw, he] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (fun n => (X n).law) Y.law
      h toST4Joint_continuous

end CriticalFK.F13

import CriticalFK.I01StatementsCoupling
import CriticalFK.P529

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P551
open I01

theorem seeds_probability : IsProbabilityMeasure seedsLaw := by
  haveI : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  unfold seedsLaw
  infer_instance

theorem blockSeeds_probability : IsProbabilityMeasure blockSeedsLaw := by
  haveI := seeds_probability
  unfold blockSeedsLaw
  infer_instance

theorem augmentedReference_probability (c : FiniteChartCode) (b : Fin c.blocks)
    (P : ℝ) : IsProbabilityMeasure (augmentedReferenceLaw c b P) := by
  haveI : IsProbabilityMeasure (referenceBlockLaw c b P) := P529.D7_14_actual_of c b P
  haveI := blockSeeds_probability
  unfold augmentedReferenceLaw
  infer_instance

theorem BlockReferenceProbability_of (h : I01.BlockReadoutBorel) :
    I01.BlockReferenceProbability := by
  intro c b P r hr
  haveI := augmentedReference_probability c b P
  exact (Measure.isProbabilityMeasure_map_iff
    (h.1 c b P r hr).aemeasurable).2 inferInstance

theorem ReferenceBlocksOnExtraction_of : I01.ReferenceBlocksOnExtraction :=
  I01.ReferenceBlocksOnExtraction_of

end CriticalFK.P551

import CriticalFK.P974SingleJumps
import CriticalFK.P930Plan

/-! P930.Gap3: transfer single side jumps to every member of a random list. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P974
open S07 P474 P930

theorem Gap3_of : CriticalFK.P930.Gap3 := by
  intro ht h z hz c μ hμ hu
  have := hμ
  refine ae_all_iff.2 fun i => ?_
  have hi := hu.mono fun _ hu => hu i
  have hp : IsProbabilityMeasure (μ.map (listSplit z i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_listSplit z i).aemeasurable).2
      inferInstance
  have hρ : S44.SplitLaw (μ.map (listSplit z i)) := by
    refine ⟨hp, ?_⟩
    exact (ae_map_iff (measurable_listSplit z i).aemeasurable
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd))).2
      (hi.mono fun _ h => listSplit_pos hz h)
  have H := cutMix_singleJumps h hρ
  rw [← listCut_law ht hz c μ i hi] at H
  exact ae_of_ae_map (measurable_listCut ht c i).aemeasurable H

end CriticalFK.P974

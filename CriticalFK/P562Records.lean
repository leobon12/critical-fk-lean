import CriticalFK.P562Probability
import CriticalFK.I01StatementsBlockExtraction

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P562
open I01

theorem blockSeedsLaw_probability : IsProbabilityMeasure blockSeedsLaw := by
  haveI : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  haveI : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  unfold blockSeedsLaw
  infer_instance

theorem blockAdapter_measurable (c : FiniteChartCode) (b : Fin c.blocks) :
    Measurable (fun z : RawChartKey c × (Fin c.blocks → BlockSeeds) =>
      (z.1.1 b, z.2 b)) := by
  have h₁ : Measurable (fun z : RawChartKey c × (Fin c.blocks → BlockSeeds) =>
      z.1.1 b) := (measurable_of_countable (fun k : RawChartKey c => k.1 b)).comp
    measurable_fst
  have h₂ : Measurable (fun z : RawChartKey c × (Fin c.blocks → BlockSeeds) =>
      z.2 b) := (measurable_pi_apply b).comp measurable_snd
  exact h₁.prodMk h₂

attribute [local irreducible] blockPayload blockParameter blockPayloadMeasurable
  blockReadoutMeasurable primaryInputMeasurable primaryNodeMeasurable

theorem blockRecord_measurable (hB : I01.BlockReadoutBorel)
    (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) (r : LocalReading c b)
    (hr : Measurable r) :
    Measurable (fun z : RawChartKey c × (Fin c.blocks → BlockSeeds) =>
      (blockParameter (z.1.1 b) P,blockPayload (z.1.1 b) (z.2 b) P r)) :=
  @Measurable.comp (RawChartKey c × (Fin c.blocks → BlockSeeds))
    (BlockAtom c b × BlockSeeds) (BlockParameter × BlockPayload)
    _ _ _ _ _ (hB.1 c b P r hr) (blockAdapter_measurable c b)

theorem recordOf_measurable (hB : I01.BlockReadoutBorel)
    (c : FiniteChartCode) (P : ℝ) (r : (b : Fin c.blocks) → LocalReading c b)
    (hr : ∀ b, Measurable (r b)) : Measurable (recordOf c P r) := by
  apply Measurable.prodMk
  · exact ((measurable_of_countable (keyScales c P)).comp measurable_fst).prodMk
      ((measurable_of_countable (keyNuisance c P)).comp measurable_fst)
  · exact Measurable.of_eval fun b => blockRecord_measurable hB c b P (r b) (hr b)

theorem completedRecordLaw_probability (hB : I01.BlockReadoutBorel)
    (c : FiniteChartCode) (hc : c.Separable) (P : ℝ) (hP : 1 < P)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b)) :
    IsProbabilityMeasure (completedRecordLaw c P r) := by
  haveI := (CompletedReferenceProbability_of c hc P hP).1
  haveI := blockSeedsLaw_probability
  exact (Measure.isProbabilityMeasure_map_iff
    (recordOf_measurable hB c P r hr).aemeasurable).2 inferInstance

end CriticalFK.P562

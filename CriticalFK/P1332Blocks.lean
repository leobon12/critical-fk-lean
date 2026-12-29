import CriticalFK.P1332Finite
import CriticalFK.P1298Assembly
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1332
open I01 P1297 P1298

abbrev BlockReadings (c : FiniteChartCode) := Fin c.blocks → BlockParameter × BlockPayload

def blockRead (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b)
    (t : BlockAtoms c × (Fin c.blocks → BlockSeeds)) : BlockReadings c :=
  fun b => (blockParameter (t.1 b) P, blockPayload (t.1 b) (t.2 b) P (r b))

theorem blockRead_measurable (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b)) :
    Measurable (blockRead c P r) :=
  Measurable.of_eval fun b => blockPair_measurable hB c P b (r b) (hr b)

theorem pair_probability (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (b : Fin c.blocks)
    (P : ℝ) (r : LocalReading c b) (hr : Measurable r) :
    IsProbabilityMeasure (referencePairLaw c b P r) := by
  have := blockLaw_probability c b P
  have := P562.blockSeedsLaw_probability
  exact (Measure.isProbabilityMeasure_map_iff (hB.1 c b P r hr).aemeasurable).2
    (show IsProbabilityMeasure (augmentedReferenceLaw c b P) by
      unfold augmentedReferenceLaw
      infer_instance)

/-- Exact independence of every block observation before completion. -/
theorem completed_blocks (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b)) :
    (completedRecordLaw c P r).map Prod.snd =
      Measure.pi (fun b => referencePairLaw c b P (r b)) := by
  have := completedRecord_probability hB c P r hr
  have := fun b => pair_probability hB c b P (r b) (hr b)
  refine pi_ext _ _ fun f => ?_
  have hm : Measurable fun x : BlockReadings c => ∏ b, f b (x b) :=
    Finset.measurable_fun_prod _ fun b _ => (f b).continuous.measurable.comp (measurable_pi_apply b)
  rw [integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
    integral_fintype_prod_eq_prod (fun b z => f b z)]
  exact blocks_integral hB c P r hr f

/-- Completing the nuisance coordinates does not change the joint block law. -/
theorem tape_blocks (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b)) :
    (blockTapeLaw c P).map (blockRead c P r) =
      Measure.pi (fun b => referencePairLaw c b P (r b)) := by
  rw [← completed_blocks hB c P r hr]
  have := completedRecord_probability hB c P r hr
  have hm := blockRead_measurable hB c P r hr
  have : IsProbabilityMeasure ((blockTapeLaw c P).map (blockRead c P r)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hm.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  rw [record_integral_full hB c P r hr (fun e => f e.2)
    (f.continuous.measurable.comp measurable_snd) ‖f‖ (fun e => f.norm_coe_le_norm _)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have := P562.nuisanceLaw_probability c P t.1
  change f (blockRead c P r t) = ∫ _n, f (blockRead c P r t) ∂nuisanceLaw c P t.1
  simp

/-- Finite products of the original extracted block laws converge, including all readers. -/
theorem blockRead_weak (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (P : ℕ → ℝ)
    (r : ℕ → (b : Fin c.blocks) → LocalReading c b) (hr : ∀ j b, Measurable (r j b))
    (ν : Fin c.blocks → Measure (BlockParameter × BlockPayload))
    (hν : ∀ b, IsProbabilityMeasure (ν b))
    (hw : ∀ b, S03.WeakLimit (fun j => referencePairLaw c b (P j) (r j b)) (ν b)) :
    S03.WeakLimit (fun j => (blockTapeLaw c (P j)).map (blockRead c (P j) (r j)))
      (Measure.pi ν) := by
  have hp := fun j b => pair_probability hB c b (P j) (r j b) (hr j b)
  let μ : ℕ → Fin c.blocks → ProbabilityMeasure (BlockParameter × BlockPayload) :=
    fun j b => ⟨referencePairLaw c b (P j) (r j b), hp j b⟩
  let ν' : Fin c.blocks → ProbabilityMeasure (BlockParameter × BlockPayload) := fun b => ⟨ν b,hν b⟩
  have ht : Tendsto μ atTop (𝓝 ν') := tendsto_pi_nhds.2 fun b =>
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 (hw b).2.2
  have hpi := (ProbabilityMeasure.continuous_pi.tendsto ν').comp ht
  have := hν
  have hp' : ∀ j, IsProbabilityMeasure
      ((blockTapeLaw c (P j)).map (blockRead c (P j) (r j))) := fun j =>
    (Measure.isProbabilityMeasure_map_iff
      (blockRead_measurable hB c (P j) (r j) (hr j)).aemeasurable).2 inferInstance
  have := hp'
  refine ⟨fun j => inferInstance, inferInstance, fun f => ?_⟩
  have hi := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hpi f
  change Tendsto (fun j => ∫ x, f x ∂Measure.pi (fun b => referencePairLaw c b (P j) (r j b)))
    atTop (𝓝 (∫ x, f x ∂Measure.pi ν)) at hi
  simpa only [tape_blocks hB c _ _ (hr _)] using hi

end CriticalFK.P1332

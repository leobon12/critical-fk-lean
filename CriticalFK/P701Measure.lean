import CriticalFK.P701Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! P701: small facts on measures and kernels. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P701

theorem map_ac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ ν : Measure X} (h : μ ≪ ν) {f : X → Y}
    (hf : AEMeasurable f ν) : μ.map f ≪ ν.map f := by
  rw [Measure.map_congr hf.ae_eq_mk, Measure.map_congr (h.ae_le hf.ae_eq_mk)]
  exact h.map hf.measurable_mk

/-- Two probability kernels into a standard Borel space agree on a measurable set. -/
theorem kernel_eq_measurable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] (k : Kernel X Z) (l : Kernel Y Z) [IsMarkovKernel k] [IsMarkovKernel l] :
    MeasurableSet {q : X × Y | k q.1 = l q.2} := by
  have he := measurableEmbedding_embeddingReal Z
  let I : ℚ → Set Z := fun r => embeddingReal Z ⁻¹' Iic (r : ℝ)
  have hI : ∀ r, MeasurableSet (I r) := fun r => he.measurable measurableSet_Iic
  have e : {q : X × Y | k q.1 = l q.2} = ⋂ r : ℚ, {q : X × Y | k q.1 (I r) = l q.2 (I r)} := by
    ext q
    simp only [mem_setOf_eq, mem_iInter]
    refine ⟨fun h r => by rw [h], fun h => ?_⟩
    have h1 : (k q.1).map (embeddingReal Z) = (l q.2).map (embeddingReal Z) := by
      have p1 : IsProbabilityMeasure ((k q.1).map (embeddingReal Z)) :=
        (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).2 inferInstance
      have p2 : IsProbabilityMeasure ((l q.2).map (embeddingReal Z)) :=
        (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).2 inferInstance
      refine ext_of_generate_finite _ Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat ?_ (by simp)
      intro s hs
      simp only [mem_iUnion, mem_singleton_iff] at hs
      obtain ⟨r, rfl⟩ := hs
      rw [Measure.map_apply he.measurable measurableSet_Iic, Measure.map_apply he.measurable measurableSet_Iic]
      exact h r
    ext s hs
    have h2 := congrArg (fun m : Measure ℝ => m (embeddingReal Z '' s)) h1
    simp only [he.map_apply, he.injective.preimage_image] at h2
    exact h2
  rw [e]
  exact MeasurableSet.iInter fun r => measurableSet_eq_fun ((k.measurable_coe (hI r)).comp measurable_fst)
    ((l.measurable_coe (hI r)).comp measurable_snd)

end CriticalFK.P701

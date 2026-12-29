import CriticalFK.I01StatementsActualDensity
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

open Set MeasureTheory
namespace CriticalFK.P563

theorem sum_borel {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] :
    BorelSpace (α ⊕ β) := ⟨by
  refine le_antisymm ?_ ?_
  · intro s hs
    have h := measurableSet_sum_iff.1 hs
    have hl : @MeasurableSet _ (borel (α ⊕ β)) (Sum.inl '' (Sum.inl ⁻¹' s)) := by
      letI : MeasurableSpace (α ⊕ β) := borel _
      letI : BorelSpace (α ⊕ β) := ⟨rfl⟩
      exact Topology.IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image.2 h.1
    have hr : @MeasurableSet _ (borel (α ⊕ β)) (Sum.inr '' (Sum.inr ⁻¹' s)) := by
      letI : MeasurableSpace (α ⊕ β) := borel _
      letI : BorelSpace (α ⊕ β) := ⟨rfl⟩
      exact Topology.IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image.2 h.2
    rw [← Set.image_preimage_inl_union_image_preimage_inr s]
    exact @MeasurableSet.union _ (borel _) _ _ hl hr
  · refine MeasurableSpace.generateFrom_le fun s hs => ?_
    exact measurableSet_sum_iff.2 ⟨(hs.preimage continuous_inl).measurableSet,
      (hs.preimage continuous_inr).measurableSet⟩⟩

instance unitReal_borel : BorelSpace (Unit ⊕ ℝ) := sum_borel
instance unitNat_borel : BorelSpace (Unit ⊕ ℕ) := sum_borel
abbrev NodeTail := ℝ × ENNReal × ENNReal × S12.SidePath ×
  (ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ)
instance nodeTail_secondCountable : SecondCountableTopology NodeTail := inferInstance
instance labels_secondCountable : SecondCountableTopology
    ((ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ)) := inferInstance
instance labelsReal_borel : BorelSpace (ℕ → Unit ⊕ ℝ) := inferInstance
instance labelsNat_borel : BorelSpace (ℕ → Unit ⊕ ℕ) := inferInstance
instance labels_borel : BorelSpace ((ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ)) := inferInstance
instance pathLabels_borel : BorelSpace
    (S12.SidePath × (ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ)) := inferInstance
instance nodeTail_borel : BorelSpace NodeTail := inferInstance
instance nodeTail_t3 : T3Space NodeTail := inferInstance
instance primaryNode_secondCountable : SecondCountableTopology S12.PrimaryNode := by
  unfold I01.primaryNodeTopology
  infer_instance
instance primaryNode_borel : BorelSpace S12.PrimaryNode := by
  unfold I01.primaryNodeTopology I01.primaryNodeMeasurable
  infer_instance
instance unitNode_borel : BorelSpace (Unit ⊕ S12.PrimaryNode) := sum_borel
instance primaryInput_secondCountable : SecondCountableTopology S12.PrimaryInput := inferInstance
instance primaryInput_borel : BorelSpace S12.PrimaryInput := by
  unfold I01.primaryInputTopology I01.primaryInputMeasurable
  infer_instance
instance blockReadout_borel : BorelSpace I01.BlockReadout := inferInstance
instance blockReadout_secondCountable : SecondCountableTopology I01.BlockReadout := inferInstance
instance blockPayload_secondCountable : SecondCountableTopology I01.BlockPayload := inferInstance
instance blockPayload_borel : BorelSpace I01.BlockPayload := inferInstance
instance blockParameter_borel : BorelSpace I01.BlockParameter := inferInstance
instance chartScales_borel : BorelSpace I01.ChartScales := inferInstance
instance chartRecord_borel (c : I01.FiniteChartCode) : BorelSpace (I01.ChartRecord c) :=
  inferInstance

instance primaryNode_metrizable : TopologicalSpace.PseudoMetrizableSpace S12.PrimaryNode :=
  inferInstance
instance primaryNode_t3 : T3Space S12.PrimaryNode := inferInstance
instance primaryNode_regular : RegularSpace S12.PrimaryNode := inferInstance
instance primaryNode_t0 : T0Space S12.PrimaryNode := inferInstance
theorem sum_regular {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [RegularSpace α] [RegularSpace β] : RegularSpace (α ⊕ β) := by
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro x s hs
  cases x with
  | inl a =>
    rw [nhds_inl] at hs
    obtain ⟨t, ht, hc, hsub⟩ := exists_mem_nhds_isClosed_subset hs
    refine ⟨Sum.inl '' t, ?_, isClosedMap_inl _ hc, ?_⟩
    · rw [nhds_inl]
      exact Filter.mem_map.2 (Filter.mem_of_superset ht (fun _ h => ⟨_, h, rfl⟩))
    · rintro _ ⟨a, ha, rfl⟩
      exact hsub ha
  | inr b =>
    rw [nhds_inr] at hs
    obtain ⟨t, ht, hc, hsub⟩ := exists_mem_nhds_isClosed_subset hs
    refine ⟨Sum.inr '' t, ?_, isClosedMap_inr _ hc, ?_⟩
    · rw [nhds_inr]
      exact Filter.mem_map.2 (Filter.mem_of_superset ht (fun _ h => ⟨_, h, rfl⟩))
    · rintro _ ⟨b, hb, rfl⟩
      exact hsub hb

instance unitNode_regular : RegularSpace (Unit ⊕ S12.PrimaryNode) := sum_regular
instance unitNode_metrizable : TopologicalSpace.PseudoMetrizableSpace
    (Unit ⊕ S12.PrimaryNode) := inferInstance
instance primaryInput_metrizable : TopologicalSpace.PseudoMetrizableSpace S12.PrimaryInput :=
  by
    unfold I01.primaryInputTopology
    infer_instance
instance blockPayload_metrizable : TopologicalSpace.PseudoMetrizableSpace I01.BlockPayload :=
  inferInstance
instance blockPair_metrizable : TopologicalSpace.PseudoMetrizableSpace
    (I01.BlockParameter × I01.BlockPayload) := inferInstance
instance chartScales_metrizable : TopologicalSpace.PseudoMetrizableSpace I01.ChartScales :=
  inferInstance
instance chartRecord_metrizable (c : I01.FiniteChartCode) :
    TopologicalSpace.PseudoMetrizableSpace (I01.ChartRecord c) := inferInstance

end CriticalFK.P563

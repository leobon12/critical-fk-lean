import CriticalFK.I01DefsTreeCharts
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! P594: the topologies of the joint limits are Borel, second countable and metrizable. -/
open Set MeasureTheory TopologicalSpace
open scoped ENNReal
namespace CriticalFK.P594
open I01

abbrev Node := Unit ⊕ S12.PrimaryNode

theorem sum_borel {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] :
    BorelSpace (α ⊕ β) := ⟨by
  refine le_antisymm (fun s hs => ?_) (MeasurableSpace.generateFrom_le fun s hs =>
    measurableSet_sum_iff.2 ⟨(hs.preimage continuous_inl).measurableSet,
      (hs.preimage continuous_inr).measurableSet⟩)
  have h := measurableSet_sum_iff.1 hs
  have hl : @MeasurableSet _ (borel (α ⊕ β)) (Sum.inl '' (Sum.inl ⁻¹' s)) := by
    let : MeasurableSpace (α ⊕ β) := borel _
    have : BorelSpace (α ⊕ β) := ⟨rfl⟩
    exact Topology.IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image.2 h.1
  have hr : @MeasurableSet _ (borel (α ⊕ β)) (Sum.inr '' (Sum.inr ⁻¹' s)) := by
    let : MeasurableSpace (α ⊕ β) := borel _
    have : BorelSpace (α ⊕ β) := ⟨rfl⟩
    exact Topology.IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image.2 h.2
  rw [← Set.image_preimage_inl_union_image_preimage_inr s]
  exact @MeasurableSet.union _ (borel _) _ _ hl hr⟩

theorem sum_metrizable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [MetrizableSpace α] [MetrizableSpace β] : MetrizableSpace (α ⊕ β) := by
  let := metrizableSpaceMetric α
  let := metrizableSpaceMetric β
  let := Metric.metricSpaceSum (X := α) (Y := β)
  infer_instance

instance unitReal_borel : BorelSpace (Unit ⊕ ℝ) := sum_borel
instance unitNat_borel : BorelSpace (Unit ⊕ ℕ) := sum_borel
instance labels_borel : BorelSpace (ℕ → Unit ⊕ ℝ) := inferInstance
instance pairs_borel : BorelSpace (ℕ → Unit ⊕ ℕ) := inferInstance
instance lists_borel : BorelSpace ((ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ)) := inferInstance
instance lists_second : SecondCountableTopology ((ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ)) := inferInstance

abbrev Tail1 := S12.SidePath × (ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ)
instance tail1_borel : BorelSpace Tail1 := Prod.borelSpace
instance tail1_second : SecondCountableTopology Tail1 := inferInstance
instance tail2_borel : BorelSpace (ℝ≥0∞ × Tail1) := Prod.borelSpace
instance tail2_second : SecondCountableTopology (ℝ≥0∞ × Tail1) := inferInstance
instance tail3_borel : BorelSpace (ℝ≥0∞ × ℝ≥0∞ × Tail1) := Prod.borelSpace
instance tail3_second : SecondCountableTopology (ℝ≥0∞ × ℝ≥0∞ × Tail1) := inferInstance
instance tail4_borel : BorelSpace (ℝ × ℝ≥0∞ × ℝ≥0∞ × Tail1) := Prod.borelSpace
instance tail4_second : SecondCountableTopology (ℝ × ℝ≥0∞ × ℝ≥0∞ × Tail1) := inferInstance
instance tail5_borel : BorelSpace (Bool × ℝ × ℝ≥0∞ × ℝ≥0∞ × Tail1) := Prod.borelSpace
instance tail5_second : SecondCountableTopology (Bool × ℝ × ℝ≥0∞ × ℝ≥0∞ × Tail1) := inferInstance
instance tail6_borel : BorelSpace (Bool × Bool × ℝ × ℝ≥0∞ × ℝ≥0∞ × Tail1) := Prod.borelSpace
instance tail6_second : SecondCountableTopology (Bool × Bool × ℝ × ℝ≥0∞ × ℝ≥0∞ × Tail1) :=
  inferInstance

instance node_second : SecondCountableTopology S12.PrimaryNode := by
  unfold I01.primaryNodeTopology
  exact inferInstanceAs (SecondCountableTopology (ℕ × Bool × Bool × ℝ × ℝ≥0∞ × ℝ≥0∞ × Tail1))
instance node_borel : BorelSpace S12.PrimaryNode := by
  unfold I01.primaryNodeTopology I01.primaryNodeMeasurable
  exact (Prod.borelSpace : BorelSpace (ℕ × Bool × Bool × ℝ × ℝ≥0∞ × ℝ≥0∞ × Tail1))
instance node_metrizable : MetrizableSpace S12.PrimaryNode := by
  unfold I01.primaryNodeTopology
  infer_instance
instance unitNode_second : SecondCountableTopology (Unit ⊕ S12.PrimaryNode) := inferInstance
instance unitNode_borel : BorelSpace (Unit ⊕ S12.PrimaryNode) := sum_borel
instance unitNode_metrizable : MetrizableSpace (Unit ⊕ S12.PrimaryNode) := sum_metrizable

instance input_second : SecondCountableTopology S12.PrimaryInput := by
  unfold I01.primaryInputTopology
  infer_instance
instance input_borel : BorelSpace S12.PrimaryInput := by
  unfold I01.primaryInputTopology I01.primaryInputMeasurable
  infer_instance
instance input_metrizable : MetrizableSpace S12.PrimaryInput := by
  unfold I01.primaryInputTopology
  infer_instance

instance readout_borel : BorelSpace BlockReadout := inferInstance
instance readout_second : SecondCountableTopology BlockReadout := inferInstance
instance readout_metrizable : MetrizableSpace BlockReadout := inferInstance
instance payload_second : SecondCountableTopology BlockPayload := inferInstance
instance payload_borel : BorelSpace BlockPayload := inferInstance
instance payload_metrizable : MetrizableSpace BlockPayload := inferInstance
instance mode_second : SecondCountableTopology EntryMode := inferInstance
instance mode_borel : BorelSpace EntryMode := by
  have h : BorelSpace ((Bool × Bool) × (ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ)) := Prod.borelSpace
  unfold I01.entryModeTopology I01.entryModeMeasurable
  exact (Prod.borelSpace : BorelSpace (Bool × (Bool × Bool) × (ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ)))
instance mode_metrizable : MetrizableSpace EntryMode := by
  unfold I01.entryModeTopology
  infer_instance
instance scales_second : SecondCountableTopology ChartScales := inferInstance
instance scales_borel : BorelSpace ChartScales := by
  unfold I01.chartScalesTopology I01.chartScalesMeasurable
  infer_instance
instance scales_metrizable : MetrizableSpace ChartScales := by
  unfold I01.chartScalesTopology
  infer_instance
instance parameter_borel : BorelSpace BlockParameter := inferInstance
instance parameter_second : SecondCountableTopology BlockParameter := inferInstance

instance pair_opens (c : FiniteChartCode) :
    BorelSpace (Fin c.blocks → BlockParameter × BlockPayload) := inferInstance
instance modes_borel (c : FiniteChartCode) :
    BorelSpace (Option (Fin c.blocks) → ℕ → EntryMode) := inferInstance
instance trees_borel (c : FiniteChartCode) :
    BorelSpace (Option (Fin c.blocks) → ℕ → S12.PrimaryInput) := inferInstance
instance modes_second (c : FiniteChartCode) :
    SecondCountableTopology (Option (Fin c.blocks) → ℕ → EntryMode) := inferInstance
instance trees_second (c : FiniteChartCode) :
    SecondCountableTopology (Option (Fin c.blocks) → ℕ → S12.PrimaryInput) := inferInstance
instance cut_borel (c : FiniteChartCode) : BorelSpace (ChartCut c) := by
  unfold I01.chartCutTopology I01.chartCutMeasurable
  infer_instance
instance cut_second (c : FiniteChartCode) : SecondCountableTopology (ChartCut c) := by
  unfold I01.chartCutTopology
  infer_instance
instance blockJoint_borel (c : FiniteChartCode) : BorelSpace (BlockJoint c) := by
  unfold I01.blockJointTopology I01.blockJointMeasurable
  infer_instance

end CriticalFK.P594

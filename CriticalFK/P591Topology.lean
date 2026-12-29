import CriticalFK.I01DefsTreeCharts
import Mathlib.Topology.Metrizable.Urysohn

/-! The space of chart cuts is Borel, second countable and pseudometrizable. The instances are
given by explicit terms, since the search through all coordinates of a node does not end. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P591
open I01

/-- The three properties used for weak limits. -/
structure Nice (X : Type*) [TopologicalSpace X] [MeasurableSpace X] : Prop where
  borel : BorelSpace X
  second : SecondCountableTopology X
  metric : TopologicalSpace.PseudoMetrizableSpace X

section Generic
variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y]
  [MeasurableSpace Y]

theorem nice_of [BorelSpace X] [SecondCountableTopology X]
    [TopologicalSpace.PseudoMetrizableSpace X] : Nice X := ⟨inferInstance,inferInstance,inferInstance⟩

theorem Nice.prod (hX : Nice X) (hY : Nice Y) : Nice (X × Y) := by
  have := hX.borel; have := hX.second; have := hX.metric
  have := hY.borel; have := hY.second; have := hY.metric
  exact nice_of

theorem Nice.pi {ι : Type*} [Countable ι] (hX : Nice X) : Nice (ι → X) := by
  have := hX.borel; have := hX.second; have := hX.metric
  exact nice_of

theorem sum_borel [BorelSpace X] [BorelSpace Y] : BorelSpace (X ⊕ Y) := ⟨by
  refine le_antisymm ?_ ?_
  · intro s hs
    have h := measurableSet_sum_iff.1 hs
    have hl : @MeasurableSet _ (borel (X ⊕ Y)) (Sum.inl '' (Sum.inl ⁻¹' s)) := by
      let _ : MeasurableSpace (X ⊕ Y) := borel _
      have : BorelSpace (X ⊕ Y) := ⟨rfl⟩
      exact Topology.IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image.2 h.1
    have hr : @MeasurableSet _ (borel (X ⊕ Y)) (Sum.inr '' (Sum.inr ⁻¹' s)) := by
      let _ : MeasurableSpace (X ⊕ Y) := borel _
      have : BorelSpace (X ⊕ Y) := ⟨rfl⟩
      exact Topology.IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image.2 h.2
    rw [← Set.image_preimage_inl_union_image_preimage_inr s]
    exact @MeasurableSet.union _ (borel _) _ _ hl hr
  · refine MeasurableSpace.generateFrom_le fun s hs => ?_
    exact measurableSet_sum_iff.2 ⟨(hs.preimage continuous_inl).measurableSet,
      (hs.preimage continuous_inr).measurableSet⟩⟩

/-- The sum is regular and second countable (Urysohn). -/
theorem sum_metric [TopologicalSpace.PseudoMetrizableSpace X]
    [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology X]
    [SecondCountableTopology Y] : TopologicalSpace.PseudoMetrizableSpace (X ⊕ Y) := by
  have : RegularSpace (X ⊕ Y) := by
    refine .of_exists_mem_nhds_isClosed_subset fun z s hs => ?_
    cases z with
    | inl z =>
      obtain ⟨t,ht,hc,hts⟩ := exists_mem_nhds_isClosed_subset
        (Topology.IsOpenEmbedding.inl.continuous.continuousAt.preimage_mem_nhds hs)
      exact ⟨Sum.inl '' t,Topology.IsOpenEmbedding.inl.image_mem_nhds.2 ht,
        Topology.IsClosedEmbedding.inl.isClosedMap t hc,image_subset_iff.2 hts⟩
    | inr z =>
      obtain ⟨t,ht,hc,hts⟩ := exists_mem_nhds_isClosed_subset
        (Topology.IsOpenEmbedding.inr.continuous.continuousAt.preimage_mem_nhds hs)
      exact ⟨Sum.inr '' t,Topology.IsOpenEmbedding.inr.image_mem_nhds.2 ht,
        Topology.IsClosedEmbedding.inr.isClosedMap t hc,image_subset_iff.2 hts⟩
  exact TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology _

theorem Nice.sum (hX : Nice X) (hY : Nice Y) : Nice (X ⊕ Y) := by
  have := hX.borel; have := hX.second; have := hX.metric
  have := hY.borel; have := hY.second; have := hY.metric
  exact ⟨sum_borel,inferInstance,sum_metric⟩

end Generic

theorem sidePath_nice : Nice S12.SidePath :=
  ⟨GMCTilings.CadlagPath.instBorelSpace,inferInstance,UniformSpace.pseudoMetrizableSpace⟩

theorem unit_nice : Nice Unit := nice_of
theorem labels_nice : Nice (ℕ → Unit ⊕ ℝ) := (unit_nice.sum nice_of).pi
theorem order_nice : Nice (ℕ → Unit ⊕ ℕ) := (unit_nice.sum nice_of).pi

theorem node_nice : Nice S12.PrimaryNode :=
  (nice_of (X := ℕ)).prod <| (nice_of (X := Bool)).prod <| (nice_of (X := Bool)).prod <|
    (nice_of (X := ℝ)).prod <| (nice_of (X := ℝ≥0∞)).prod <| (nice_of (X := ℝ≥0∞)).prod <|
      sidePath_nice.prod <| labels_nice.prod order_nice

theorem input_nice : Nice S12.PrimaryInput := (unit_nice.sum node_nice).pi

theorem mode_nice : Nice EntryMode :=
  (nice_of (X := Bool)).prod <| (nice_of (X := Bool × Bool)).prod <| labels_nice.prod order_nice

theorem scales_nice : Nice ChartScales :=
  (nice_of (X := ℕ → ℝ)).prod <| (nice_of (X := ℕ → ℝ)).prod sidePath_nice.pi

/-- Modes and continuation trees of all entries. -/
abbrev CutEntries (c : FiniteChartCode) :=
  (Option (Fin c.blocks) → ℕ → EntryMode) × (Option (Fin c.blocks) → ℕ → S12.PrimaryInput)

theorem entries_nice (c : FiniteChartCode) : Nice (CutEntries c) :=
  mode_nice.pi.pi.prod input_nice.pi.pi

theorem cut_nice (c : FiniteChartCode) : Nice (ChartCut c) := scales_nice.prod (entries_nice c)

theorem cut_standard (c : FiniteChartCode) : StandardBorelSpace (ChartCut c) := by
  have h1 : StandardBorelSpace (Option (Fin c.blocks) → ℕ → EntryMode) := inferInstance
  have h2 : StandardBorelSpace (Option (Fin c.blocks) → ℕ → S12.PrimaryInput) := inferInstance
  have h3 : StandardBorelSpace (CutEntries c) := StandardBorelSpace.prod
  exact (StandardBorelSpace.prod : StandardBorelSpace (ChartScales × CutEntries c))

end CriticalFK.P591
#print axioms CriticalFK.P591.cut_nice
#print axioms CriticalFK.P591.cut_standard

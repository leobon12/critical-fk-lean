import CriticalFK.I01StatementsActualDensity
import Mathlib.Topology.Metrizable.Urysohn

/-! The spaces of the axes, payloads and outside data are second countable, pseudometrizable
and Borel. (Own copy: `P563Topology` is an unfinished draft.) -/
noncomputable section
open Set MeasureTheory TopologicalSpace
namespace CriticalFK.P564
open I01

theorem sum_borel {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] :
    BorelSpace (α ⊕ β) := ⟨by
  refine le_antisymm ?_ ?_
  · intro s hs
    have h := measurableSet_sum_iff.1 hs
    have hl : @MeasurableSet _ (borel (α ⊕ β)) (Sum.inl '' (Sum.inl ⁻¹' s)) := by
      letI : MeasurableSpace (α ⊕ β) := borel _
      haveI : BorelSpace (α ⊕ β) := ⟨rfl⟩
      exact Topology.IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image.2 h.1
    have hr : @MeasurableSet _ (borel (α ⊕ β)) (Sum.inr '' (Sum.inr ⁻¹' s)) := by
      letI : MeasurableSpace (α ⊕ β) := borel _
      haveI : BorelSpace (α ⊕ β) := ⟨rfl⟩
      exact Topology.IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image.2 h.2
    rw [← Set.image_preimage_inl_union_image_preimage_inr s]
    exact @MeasurableSet.union _ (borel _) _ _ hl hr
  · refine MeasurableSpace.generateFrom_le fun s hs => ?_
    exact measurableSet_sum_iff.2 ⟨(hs.preimage continuous_inl).measurableSet,
      (hs.preimage continuous_inr).measurableSet⟩⟩

/-- The three properties together, so that they are found in small steps. -/
structure Good (α : Type*) [TopologicalSpace α] [MeasurableSpace α] : Prop where
  sc : SecondCountableTopology α
  pm : PseudoMetrizableSpace α
  bo : BorelSpace α

theorem good_of (α : Type*) [TopologicalSpace α] [MeasurableSpace α]
    [h1 : SecondCountableTopology α] [h2 : PseudoMetrizableSpace α] [h3 : BorelSpace α] :
    Good α := ⟨h1, h2, h3⟩

theorem Good.prod {α β : Type*} [TopologicalSpace α] [MeasurableSpace α] [TopologicalSpace β]
    [MeasurableSpace β] (a : Good α) (b : Good β) : Good (α × β) := by
  obtain ⟨_, _, _⟩ := a
  obtain ⟨_, _, _⟩ := b
  exact good_of _

theorem Good.pi {ι α : Type*} [Countable ι] [TopologicalSpace α] [MeasurableSpace α]
    (a : Good α) : Good (ι → α) := by
  obtain ⟨_, _, _⟩ := a
  exact good_of _

theorem Good.sum {α β : Type*} [TopologicalSpace α] [MeasurableSpace α] [TopologicalSpace β]
    [MeasurableSpace β] (a : Good α) (b : Good β) : Good (α ⊕ β) := by
  obtain ⟨_, _, _⟩ := a
  obtain ⟨_, _, _⟩ := b
  letI := pseudoMetrizableSpacePseudoMetric α
  letI := pseudoMetrizableSpacePseudoMetric β
  haveI : RegularSpace (α ⊕ β) := inferInstance
  exact ⟨inferInstance, inferInstance, sum_borel⟩

theorem good_path : Good S12.SidePath := good_of _
theorem good_labels : Good (ℕ → Unit ⊕ ℝ) := ((good_of Unit).sum (good_of ℝ)).pi
theorem good_order : Good (ℕ → Unit ⊕ ℕ) := ((good_of Unit).sum (good_of ℕ)).pi

theorem good_node : Good S12.PrimaryNode :=
  (good_of ℕ).prod ((good_of Bool).prod ((good_of Bool).prod ((good_of ℝ).prod
    ((good_of ENNReal).prod ((good_of ENNReal).prod (good_path.prod
      (good_labels.prod good_order)))))))

theorem good_input : Good S12.PrimaryInput := ((good_of Unit).sum good_node).pi
theorem good_mode : Good EntryMode :=
  (good_of Bool).prod ((good_of (Bool × Bool)).prod (good_labels.prod good_order))
theorem good_rest : Good OutsideRest := good_mode.pi.pi.prod (good_mode.pi.prod good_input.pi)
theorem good_scales : Good ChartScales :=
  (good_of ℝ).pi.prod ((good_of ℝ).pi.prod good_path.pi)
theorem good_readout : Good BlockReadout :=
  good_path.prod ((good_of ENNReal).prod ((good_of ℝ).pi.prod (good_of ENNReal)))
theorem good_payload : Good BlockPayload := good_readout.pi.prod good_input.pi
theorem good_payloads (n : ℕ) : Good (Fin n → BlockPayload) := good_payload.pi

#print axioms good_rest
#print axioms good_payloads
end CriticalFK.P564

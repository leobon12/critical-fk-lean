import CriticalFK.P1290Bridge
import CriticalFK.P559Plan

/-! The joint-record space, with its installed J1 product topology, is second
countable and pseudometrizable, and its installed sigma algebra is Borel. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1290
open I01 P559

/-- The three topological facts used, for the installed structures. -/
structure Nice (X : Type) [TopologicalSpace X] [MeasurableSpace X] : Prop where
  sc : SecondCountableTopology X
  pm : PseudoMetrizableSpace X
  bo : BorelSpace X

section Closure
variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]

theorem Nice.of [SecondCountableTopology X] [PseudoMetrizableSpace X] [BorelSpace X] : Nice X :=
  ⟨inferInstance, inferInstance, inferInstance⟩

theorem Nice.prod (h : Nice X) (k : Nice Y) : Nice (X × Y) := by
  have := h.sc; have := h.pm; have := h.bo
  have := k.sc; have := k.pm; have := k.bo
  exact Nice.of

theorem Nice.pi {ι : Type} [Countable ι] (h : Nice X) : Nice (ι → X) := by
  have := h.sc; have := h.pm; have := h.bo
  exact Nice.of

theorem Nice.sum (h : Nice X) (k : Nice Y) : Nice (X ⊕ Y) := by
  have := h.sc; have := h.pm; have := h.bo
  have := k.sc; have := k.pm; have := k.bo
  let := pseudoMetrizableSpacePseudoMetric X
  let := pseudoMetrizableSpacePseudoMetric Y
  refine ⟨inferInstance, inferInstance, ⟨le_antisymm ?_ ?_⟩⟩
  · intro s hs
    have h := measurableSet_sum_iff.1 hs
    let : MeasurableSpace (X ⊕ Y) := borel _
    have : BorelSpace (X ⊕ Y) := ⟨rfl⟩
    rw [← Set.image_preimage_inl_union_image_preimage_inr s]
    exact (IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image.2 h.1).union
      (IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image.2 h.2)
  · refine MeasurableSpace.generateFrom_le fun s hs => ?_
    exact measurableSet_sum_iff.2 ⟨(hs.preimage continuous_inl).measurableSet,
      (hs.preimage continuous_inr).measurableSet⟩

end Closure

theorem nice_path : Nice S12.SidePath := Nice.of
theorem nice_labels : Nice (ℕ → Unit ⊕ ℝ) := (Nice.of.sum Nice.of).pi
theorem nice_order : Nice (ℕ → Unit ⊕ ℕ) := (Nice.of.sum Nice.of).pi

theorem nice_node : Nice S12.PrimaryNode :=
  Nice.of.prod (Nice.of.prod (Nice.of.prod (Nice.of.prod (Nice.of.prod
    (Nice.of.prod (nice_path.prod (nice_labels.prod nice_order)))))))

theorem nice_tree : Nice S12.PrimaryInput := (Nice.of.sum nice_node).pi

theorem nice_mode : Nice EntryMode :=
  Nice.of.prod (Nice.of.prod (nice_labels.prod nice_order))

theorem nice_payload : Nice BlockPayload :=
  (nice_path.prod (Nice.of.prod (Nice.of.prod Nice.of))).pi.prod nice_tree.pi

theorem nice_parameter : Nice BlockParameter := Nice.of.prod nice_path.pi

theorem nice_cut (c : FiniteChartCode) : Nice (ChartCut c) :=
  (Nice.of.prod (Nice.of.prod nice_path.pi)).prod
    (nice_mode.pi.pi.prod nice_tree.pi.pi)

theorem nice_joint (c : FiniteChartCode) : Nice (BlockJoint c) :=
  nice_tree.prod ((nice_parameter.prod nice_payload).pi.prod (nice_cut c))

theorem Gap2_of : CriticalFK.P559.Gap2 := by
  intro c
  have := (nice_joint c).pm
  have := (nice_joint c).bo
  exact ⟨fun μ ν S B hw hc ε hε => coupling_open_estimate (emptyJoint c) μ ν S B hw hc ε hε,
    fun μ ν C hw hC _ h0 => closed_support μ ν C hw hC h0⟩

#print axioms Gap2_of
end CriticalFK.P1290

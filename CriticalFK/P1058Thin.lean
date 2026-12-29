import CriticalFK.P1058Dim
import CriticalFK.P1058DimMeas
import CriticalFK.P613Disk
import CriticalFK.P614Transport

/-! P1058: almost surely all loops of the nested CLE4 in the disk are thin (dimension at most `3/2`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P1058
open S10 ST3 P38

/-- All loops of a nested CLE4 have dimension at most `3/2`. -/
theorem ae_nested_dim {D : Set Sph} {μ : ProbabilityMeasure LoopCollection} (hμ : S43.IsNestedCLE4In D μ) :
    ∀ᵐ Γ ∂(μ : Measure LoopCollection), ∀ i : Occurrence Γ, dimH (S49.flat (occurrenceLoop i).trace) ≤ D0 := by
  obtain ⟨U, hU, _, F, hF, he, hread⟩ := hμ
  let : IsProbabilityMeasure (gffLaw U (fun _ => 0)) := P201.gff_prob hU.2 0
  have hfresh : ∀ V : Window, P25.BoundedDisk V → ∀ c : ℝ, ∀ᵐ k ∂gffLaw V (fun _ => c), FreshLow (1 + 4 / 8) V c k := fun V hV c => by
    filter_upwards [ae_layer_dim hV c] with k hk n hn
    exact ⟨boundary_pole (hV.2.subset (P202.cell_le' _ _ _)), hk n hn⟩
  have hall := P38.ae_all_node_properties_null P201.U6_1a_new.1 (null_freshLow _) hfresh hU 0
  have hr : ∀ᵐ h ∂gffLaw U (fun _ => 0), ∀ i : Occurrence (F h), dimH (S49.flat (occurrenceLoop i).trace) ≤ D0 := by
    filter_upwards [hall, hread] with h hh hr
    obtain ⟨⟨e, he⟩, -⟩ := hr
    intro i
    obtain ⟨⟨s, hne, ha⟩, rfl⟩ := e.surjective i
    rw [(he _).2]
    cases s with
    | nil => exact (hne rfl).elim
    | cons n s =>
      have ha' : P38.ActiveNode U 0 h (n :: s) := (P38.s43_activeNode U 0 h (n :: s)).1 ha
      have hp := (hh s ha'.1 n ha'.2).2
      simpa only [S49.flat, P38.s43_nodeState, P38.nodeState,
        P38.nodeLayer, P38.rootLayer, P38.windowBoundary, Compacts.coe_mk] using hp
  rw [← he]
  let _ := ST3.collection_polish
  exact Lib.AeFactor.ae_map_of_aemeasurable hF hr

/-- **The loops are thin.** -/
theorem ae_thin (H : S43.NestedDisk) (W : Window) :
    ∀ᵐ Γ ∂S49.nest, ∀ i : Occurrence Γ, MoT.S15O1.IsThin W (S49.flat (occurrenceLoop i).trace) := by
  filter_upwards [ae_nested_dim (P613.nest_spec H)] with Γ h i
  refine ⟨W.isOpen.sdiff ((P170.trace_isClosed _).preimage OnePoint.continuous_coe), ?_⟩
  exact MoT.S15O1.lt_of_le_dim (k := 4) le_rfl ((dimH_mono inter_subset_right).trans (h i))

#print axioms ae_thin
end CriticalFK.P1058

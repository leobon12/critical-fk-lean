import CriticalFK.P613Disk
import CriticalFK.P38DiskLaw
import CriticalFK.P157Inside
import CriticalFK.P201Loops

/-! P760: almost surely the nested loops of the unit disk are simple, disjoint and inside the open disk.
(The argument of `P726.nest_geometry`, repeated so that this group does not import the group P626.) -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P760
open S49 ST3

theorem readout_in {U : Window} {c : ℝ} {k : Fld U} {Γ : LoopCollection}
    (hc : P38.ChildClosureInside U c k) (hr : S43.IsNestedReadout U c k Γ)
    (i : Occurrence Γ) : (occurrenceLoop i).trace ⊆ onSphere U := by
  obtain ⟨e, he⟩ := hr
  obtain ⟨⟨s, hs, ha⟩, rfl⟩ := e.surjective i
  rw [(he _).2]
  cases s with
  | nil => exact (hs rfl).elim
  | cons n s =>
    rw [P38.s43_nodeState]
    exact frontier_subset_closure.trans ((hc s n ((P38.s43_activeNode U c k _).1 ha)).trans
      (image_mono (P38.node_domain_subset_root U c k s)))

theorem nest_inside (H : S43.NestedDisk) :
    ∀ᵐ Γ ∂nest, Γ.IsSimpleDisjoint ∧
      ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ S43.disk 1 := by
  obtain ⟨F, hF, he, hr⟩ := P38.s43_disk_witness (W := P38.roundWindow 1) (P613.nest_spec H)
  have hi := P38.ae_childClosureInside P201.U6_1a_new.1 (P38.roundWindow_boundedDisk one_pos) 0
  let A : Set LoopCollection := {Γ | Γ.IsSimpleDisjoint ∧
      ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ S43.disk 1}
  have hn : NullMeasurableSet A nest :=
    (P38.null_simpleDisjoint nest inferInstance).inter P157.measurable_inside.nullMeasurableSet
  have hN : nest = (gffLaw (P38.roundWindow 1) (fun _ => 0)).map F := he.symm
  rw [hN] at hn ⊢
  rw [ae_iff]
  change ((gffLaw (P38.roundWindow 1) (fun _ => 0)).map F) Aᶜ = 0
  rw [Measure.map_apply₀ hF hn.compl]
  refine ae_iff.1 ?_
  filter_upwards [hr, hi] with k hk hc
  exact ⟨hk.2, readout_in hc hk.1⟩

end CriticalFK.P760

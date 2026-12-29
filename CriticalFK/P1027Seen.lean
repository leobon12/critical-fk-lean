import CriticalFK.P609Core
import CriticalFK.P611Loop

/-! P1027: assembly of the loops of a closed region from its boundary and
the loops of the fresh readout. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P1027
open ST3 CriticalFK.P609 CriticalFK.P38
open CriticalFK.S49 (withEdge)

theorem seen_edge {f : SphereMap} {φ : Sph ≃ₜ Sph} {D : Set Sph} (hD : φ '' D = f '' half)
    (hfr : frontier (f '' half) = f '' frontier half) {Γ Δ Λ : LoopCollection}
    (b : Option (Occurrence Δ) ≃ {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ closure D})
    (hb : ∀ i, (occurrenceLoop (b (some i)).1).trace = (occurrenceLoop i).trace)
    (hb0 : (occurrenceLoop (b none).1).trace = frontier D)
    (hs : Seen f (mapCollection φ Δ) Λ) : Seen f (mapCollection φ Γ) (withEdge Λ) := by
  obtain ⟨g, g1, g2, g3⟩ := P611.withEdge_spec Λ
  obtain ⟨d, hd⟩ := hs
  obtain ⟨m, hm⟩ := mapCollection_spec φ Δ
  obtain ⟨w, hw⟩ := mapCollection_spec φ Γ
  have hcl : φ '' closure D = closure (f '' half) := by rw [φ.image_closure, hD]
  have hall : ∀ i : Occurrence (mapCollection φ Δ), (occurrenceLoop i).trace ⊆ closure (f '' half) := fun i => by
    obtain ⟨j, rfl⟩ := m.surjective i
    rw [hm, loop_map_trace, ← hcl, ← hb j]
    exact image_mono (b (some j)).2
  let a : Occurrence Λ ≃ Occurrence Δ := d.trans ((Equiv.subtypeUnivEquiv hall).trans m.symm)
  have ha : ∀ j, (occurrenceLoop (d j).1).trace = φ '' (occurrenceLoop (a j)).trace := fun j => by
    rw [← loop_map_trace, ← hm]
    exact congrArg (fun i => (occurrenceLoop i).trace) (m.apply_symm_apply (d j).1).symm
  let W : {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ closure D} ≃
      {i : Occurrence (mapCollection φ Γ) // (occurrenceLoop i).trace ⊆ closure (f '' half)} :=
    w.subtypeEquiv fun i => by rw [hw, loop_map_trace, ← hcl, image_subset_image_iff φ.injective]
  have hW : ∀ i, (occurrenceLoop (W i).1).trace = φ '' (occurrenceLoop i.1).trace := fun i => by
    show (occurrenceLoop (w i.1)).trace = _
    rw [hw, loop_map_trace]
  refine ⟨g.symm.trans ((Equiv.optionCongr a).trans (b.trans W)), fun i => ?_⟩
  obtain ⟨j, rfl⟩ := g.surjective i
  show _ ∧ _ ∧ (occurrenceLoop (W (b (Equiv.optionCongr a (g.symm (g j))))).1).trace = _
  rw [g.symm_apply_apply, hW]
  rcases j with _ | j
  · refine ⟨g2, g3 ▸ frontier_subset_closure, ?_⟩
    show φ '' (occurrenceLoop (b none).1).trace = _
    rw [hb0, g3, φ.image_frontier, hD, hfr]
  · rw [g1]
    refine ⟨(hd j).1, (hd j).2.1, ?_⟩
    show φ '' (occurrenceLoop (b (some (a j))).1).trace = _
    rw [hb, ← ha, (hd j).2.2]

end CriticalFK.P1027

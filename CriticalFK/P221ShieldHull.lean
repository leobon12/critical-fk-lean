import CriticalFK.P221InternalComponents
import CriticalFK.P220Differences

/-! Closed protected regions supplied by a shield. The protected set in
`SharedShield` need not be open. Filling its complementary components
produces a closed region without changing the separating curve. -/
noncomputable section
open Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11

section topology
variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]

def protectedHull (T B : Set X) : Set X :=
  T ∪ {x | x ∉ T ∧ connectedComponentIn Tᶜ x ⊆ B}

theorem subset_protectedHull (T B : Set X) : T ⊆ protectedHull T B :=
  subset_union_left

theorem protectedHull_subset {T B : Set X} (hTB : T ⊆ B) :
    protectedHull T B ⊆ B := by
  rintro x (hx | ⟨hx, hc⟩)
  · exact hTB hx
  · exact hc (mem_connectedComponentIn hx)

theorem protectedHull_component {T B : Set X} {x : X}
    (hx : x ∈ protectedHull T B) (hxT : x ∉ T) :
    connectedComponentIn Tᶜ x ⊆ protectedHull T B := by
  have hc : connectedComponentIn Tᶜ x ⊆ B := (hx.resolve_left hxT).2
  intro y hy
  exact Or.inr ⟨connectedComponentIn_subset _ _ hy, by
    rw [← connectedComponentIn_eq hy]; exact hc⟩

theorem protectedHull_closed {T B : Set X} (hT : IsClosed T) :
    IsClosed (protectedHull T B) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hxT : x ∉ T := fun h => hx (Or.inl h)
  have hc : ¬ connectedComponentIn Tᶜ x ⊆ B := fun h => hx (Or.inr ⟨hxT, h⟩)
  apply Filter.mem_of_superset
    (hT.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hxT))
  intro y hy hhy
  have hyT := connectedComponentIn_subset _ _ hy
  have hcy := (hhy.resolve_left hyT).2
  rw [← connectedComponentIn_eq hy] at hcy
  exact hc hcy

theorem frontier_protectedHull {T B : Set X} (hT : IsClosed T) :
    frontier (protectedHull T B) ⊆ T := by
  intro x hx
  by_contra hxT
  have hxH : x ∈ protectedHull T B := (protectedHull_closed hT).closure_eq ▸ hx.1
  exact hx.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (hT.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hxT))
    (protectedHull_component hxH hxT)))

theorem preconnected_protectedHull {T B D : Set X} (hD : IsPreconnected D)
    (hDT : Disjoint D T) {x : X} (hxD : x ∈ D) (hxH : x ∈ protectedHull T B) :
    D ⊆ B := by
  have hsub : D ⊆ Tᶜ := fun y hy => fun ht => hDT.le_bot ⟨hy, ht⟩
  exact (hD.subset_connectedComponentIn hxD hsub).trans
    (hxH.resolve_left (hsub hxD)).2

theorem closure_preconnected_protectedHull {T B D : Set X} (hT : IsClosed T)
    (hD : IsPreconnected D) (hDT : Disjoint D T)
    {x : X} (hxD : x ∈ closure D) (hxH : x ∈ protectedHull T B) (hxT : x ∉ T) :
    closure D ⊆ closure B := by
  let C := connectedComponentIn Tᶜ x
  have hC : IsOpen C := hT.isOpen_compl.connectedComponentIn
  obtain ⟨y, hyC, hyD⟩ := (_root_.mem_closure_iff.mp hxD) C hC
    (mem_connectedComponentIn hxT)
  exact closure_mono (preconnected_protectedHull hD hDT hyD
    (protectedHull_component hxH hxT hyC))

theorem frontier_complement_component {T : Set X} (hT : IsClosed T)
    {x : X} (hx : x ∉ T) : frontier (connectedComponentIn Tᶜ x) ⊆ T := by
  intro y hy
  by_contra hyT
  have hyC := closure_component_inter_subset Tᶜ hx ⟨hy.1, hyT⟩
  exact hy.2 (hT.isOpen_compl.connectedComponentIn.interior_eq.symm ▸ hyC)

theorem protectedHulls_contact [PreconnectedSpace X]
    {T A R B : Set X} (hT : IsClosed T) (hR : IsClosed R)
    (hmeet : (protectedHull T A ∩ protectedHull R B).Nonempty)
    (hproper : protectedHull T A ∩ protectedHull R B ≠ univ) :
    (T ∩ protectedHull R B).Nonempty ∨ (protectedHull T A ∩ R).Nonempty := by
  obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr ⟨hmeet, hproper⟩
  rcases frontier_inter_subset _ _ hx with hx | hx
  · exact Or.inl ⟨x, frontier_protectedHull hT hx.1,
      (protectedHull_closed hR).closure_eq ▸ hx.2⟩
  · exact Or.inr ⟨x, (protectedHull_closed hT).closure_eq ▸ hx.1,
      frontier_protectedHull hR hx.2⟩

end topology

def shieldTrace (H : SharedShield) : Set Sph := ⋃ i, (H.arcs i).trace

theorem shieldTrace_closed (H : SharedShield) : IsClosed (shieldTrace H) :=
  isClosed_iUnion_of_finite fun i => P220.curveTrace_closed (H.arcs i)

theorem shieldTrace_nonempty (H : SharedShield) : (shieldTrace H).Nonempty :=
  ⟨(H.arcs 0).start, mem_iUnion.mpr ⟨0, P220.curve_start_mem _⟩⟩

theorem shieldTrace_subset {J : ExtensionArray} {H : SharedShield}
    (hH : ShieldGeometry J H) : shieldTrace H ⊆ H.comparison := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact ((hH.1 0).2 i).1.2 hi

theorem shield_inside_hull {J : ExtensionArray} {H : SharedShield}
    (hH : ShieldGeometry J H) : H.inside ⊆ protectedHull (shieldTrace H) H.comparison := by
  intro x hx
  by_cases ht : x ∈ shieldTrace H
  · exact Or.inl ht
  · refine Or.inr ⟨ht, ?_⟩
    obtain ⟨γ, _, hγ, hsep⟩ := hH.2
    intro y hy
    by_contra hyB
    exact hsep x hx y hyB (hγ.symm ▸ hy)

theorem shield_hull_compact {J : ExtensionArray} {H : SharedShield}
    (hH : ShieldGeometry J H) :
    IsCompact (protectedHull (shieldTrace H) H.comparison) :=
  (protectedHull_closed (shieldTrace_closed H)).isCompact

theorem shield_hull_subset {J : ExtensionArray} {H : SharedShield}
    (hH : ShieldGeometry J H) :
    protectedHull (shieldTrace H) H.comparison ⊆ H.comparison :=
  protectedHull_subset (shieldTrace_subset hH)

/-- A connected caller off the whole shield is internal as soon as its
closure meets a protected point away from the shield itself. -/
theorem shield_closure_barrier {J : ExtensionArray} {H : SharedShield}
    (hH : ShieldGeometry J H) {D : Set Sph} (hD : IsPreconnected D)
    (hDT : Disjoint D (shieldTrace H)) {x : Sph}
    (hxD : x ∈ closure D) (hx : x ∈ H.inside) (hxT : x ∉ shieldTrace H) :
    closure D ⊆ closure H.comparison :=
  closure_preconnected_protectedHull (shieldTrace_closed H) hD hDT hxD
    (shield_inside_hull hH hx) hxT

end CriticalFK.P221

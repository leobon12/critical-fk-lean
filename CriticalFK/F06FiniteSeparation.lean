import CriticalFK.F06SphereTopology
import MoT.Pf.S01_M4

/-! # Finite vertex sets do not separate a sphere -/

namespace CriticalFK.F06

open Set Topology MoT.Top.Moore

/-- Janiszewski and the absence of cut points imply the same assertion for every finite
set of vertices. -/
theorem sphere_finite_compl_preconnected {X : Type*} [TopologicalSpace X]
    (h : SphereLike X) {F : Set X} (hF : F.Finite) : IsPreconnected Fᶜ := by
  have := h.metrizable
  let := TopologicalSpace.metrizableSpaceMetric X
  have := h.connected
  induction F, hF using Set.Finite.induction_on with
  | empty => simpa using (isPreconnected_univ : IsPreconnected (univ : Set X))
  | @insert x S hx hS ih =>
    apply isPreconnected_of_forall_pair
    intro a ha b hb
    have haS : a ∈ Sᶜ := fun e => ha (mem_insert_of_mem x e)
    have hbS : b ∈ Sᶜ := fun e => hb (mem_insert_of_mem x e)
    have hax : a ∈ ({x} : Set X)ᶜ := fun e => ha (Or.inl e)
    have hbx : b ∈ ({x} : Set X)ᶜ := fun e => hb (Or.inl e)
    have hAS : Off S a b := ih.subset_connectedComponentIn haS subset_rfl hbS
    have hAx : Off {x} a b := (h.noCut x).subset_connectedComponentIn hax subset_rfl hbx
    have hint : IsPreconnected (({x} : Set X) ∩ S) := by
      have he : ({x} : Set X) ∩ S = ∅ := by simp [hx]
      rw [he]; exact isPreconnected_empty
    have hoff := h.jan {x} S isClosed_singleton hS.isClosed hint a b hAx hAS
    rw [singleton_union] at hoff
    exact ⟨connectedComponentIn (insert x S)ᶜ a, connectedComponentIn_subset _ _,
      mem_connectedComponentIn ha, hoff, isPreconnected_connectedComponentIn⟩

/-- A nonempty open subset of a connected Hausdorff space with more than one point
cannot be finite. -/
theorem open_not_subset_finite {X : Type*} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [Nontrivial X] {U F : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    (hF : F.Finite) : ¬ U ⊆ F := by
  intro hUF
  obtain ⟨x, hx⟩ := hne
  have hxo : IsOpen ({x} : Set X) :=
    isOpen_singleton_of_finite_mem_nhds x (hU.mem_nhds hx) (hF.subset hUF)
  have he : ({x} : Set X) = univ := IsClopen.eq_univ ⟨isClosed_singleton, hxo⟩ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := exists_ne x
  exact hy (mem_singleton_iff.1 (he.symm ▸ mem_univ y))

/-- A closed region with finite frontier and nonempty interior is the whole sphere.
This is the final coverage criterion for the recovered finite collection of faces. -/
theorem closed_eq_univ_of_finite_frontier {X : Type*} [TopologicalSpace X]
    (h : SphereLike X) {C : Set X} (hC : IsClosed C) (hne : (interior C).Nonempty)
    (hf : (frontier C).Finite) : C = univ := by
  have := h.metrizable
  let := TopologicalSpace.metrizableSpaceMetric X
  have := h.connected
  have := h.nontrivial
  have hin := open_not_subset_finite isOpen_interior hne hf
  obtain ⟨a, ha, haf⟩ := not_subset.1 hin
  apply eq_univ_of_forall
  intro b
  by_contra hb
  have hout := open_not_subset_finite hC.isOpen_compl ⟨b, hb⟩ hf
  obtain ⟨c, hc, hcf⟩ := not_subset.1 hout
  have hd : Disjoint (frontier C)ᶜ (frontier Cᶜ) := by
    rw [frontier_compl]
    exact disjoint_compl_left
  have hsub := MoT.Pf.S01_M4.subset_of_disjoint_frontier hC.isOpen_compl
    (sphere_finite_compl_preconnected h hf) hd ⟨c, hcf, hc⟩
  exact hsub haf (interior_subset ha)

end CriticalFK.F06

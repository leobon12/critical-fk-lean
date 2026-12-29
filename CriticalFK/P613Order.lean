import CriticalFK.P613Depth

noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P613
open ST3 S49 InteractingSLE.WangWu

theorem closure_inner_subset (L : Loop) :
    closure (loopInterior L) ⊆ loopInterior L ∪ L.trace := by
  have ho : IsOpen (S49.outer L) := (P170.trace_isClosed L).isOpen_compl.connectedComponentIn
  have hc : closure (loopInterior L) ⊆ (S49.outer L)ᶜ :=
    closure_minimal (fun _ h ho => h (Or.inr ho)) ho.isClosed_compl
  intro x hx
  by_cases ht : x ∈ L.trace
  · exact Or.inr ht
  · exact Or.inl (fun h => h.elim ht (hc hx))

theorem trace_subset_closure_inner {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) :
    L.trace ⊆ closure (loopInterior L) := by
  have hJ := P39.planeTrace_jordan hs hp
  rw [← P39.inside_eq_loopInterior hs hp]
  intro x hx
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, pt z = x := by
    cases x using OnePoint.rec with
    | infty => exact (hp hx).elim
    | coe z => exact ⟨z, rfl⟩
  have hz : z ∈ closure (jordanIn (P39.planeTrace L)) := by
    rw [closure_jordanIn hJ]
    exact Or.inr hx
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz, rfl⟩

theorem trace_inside_of_inner_subset {L K : Loop} (hs : L.IsSimple)
    (hp : pole ∉ L.trace) (hd : Disjoint L.trace K.trace)
    (hi : loopInterior L ⊆ loopInterior K) : L.trace ⊆ loopInterior K := by
  intro x hx
  have hh := closure_inner_subset K (closure_mono hi (trace_subset_closure_inner hs hp hx))
  exact hh.resolve_right (disjoint_left.1 hd hx)

theorem inner_subset_of_trace_inside {L K : Loop} (hs : L.IsSimple)
    (hp : pole ∉ L.trace) (hi : L.trace ⊆ loopInterior K) :
    loopInterior L ⊆ loopInterior K := by
  have hd : Disjoint L.trace K.trace := disjoint_left.2 fun x hx hk => hi hx (Or.inl hk)
  rcases P170.nested_or_disjoint hd with h | h | h
  · exact h
  · obtain ⟨x, hx⟩ := P170.trace_nonempty L
    exact (h (hi hx) (Or.inl hx)).elim
  · have hc : closure (loopInterior L) ⊆ (loopInterior K)ᶜ :=
      closure_minimal (fun x hx => disjoint_left.1 h hx)
        (P170.isOpen_inner K).isClosed_compl
    obtain ⟨x, hx⟩ := P170.trace_nonempty L
    exact (hc (trace_subset_closure_inner hs hp hx) (hi hx)).elim

/-- A bounded open window lies on the finite side of its boundary loop. -/
theorem window_subset_inner {W : Window} {L : Loop}
    (hb : Bornology.IsBounded (points W)) (he : L.trace = frontier (onSphere W)) :
    onSphere W ⊆ loopInterior L := by
  have hc : closure (onSphere W) ⊆ pt '' closure (points W) :=
    closure_minimal (image_mono subset_closure)
      (hb.isCompact_closure.image OnePoint.continuous_coe).isClosed
  have hpole : pole ∉ closure (onSphere W) :=
    fun h => OnePoint.infty_notMem_image_coe (hc h)
  have ho : IsOpen (onSphere W) := OnePoint.isOpenMap_coe _ W.isOpen
  have hp : pole ∉ L.trace := fun h => hpole (frontier_subset_closure (he ▸ h))
  have houter : S49.outer L ⊆ (closure (onSphere W))ᶜ := by
    have hcov : S49.outer L ⊆ onSphere W ∪ (closure (onSphere W))ᶜ := by
      intro x hx
      by_cases h : x ∈ onSphere W
      · exact Or.inl h
      · right
        intro hcl
        have ht : x ∈ frontier (onSphere W) := by
          rw [ho.frontier_eq]
          exact ⟨hcl, h⟩
        exact connectedComponentIn_subset _ _ hx (he.symm ▸ ht)
    have hd : Disjoint (onSphere W) (closure (onSphere W))ᶜ :=
      disjoint_left.2 fun _ h hn => hn (subset_closure h)
    rcases isPreconnected_connectedComponentIn.subset_or_subset ho
      isClosed_closure.isOpen_compl hd hcov with h | h
    · exact (OnePoint.infty_notMem_image_coe (h (mem_connectedComponentIn hp))).elim
    · exact h
  intro x hx
  rintro (ht | hout)
  · have hft : x ∈ frontier (onSphere W) := he ▸ ht
    rw [ho.frontier_eq] at hft
    exact hft.2 hx
  · exact houter hout (subset_closure hx)

end CriticalFK.P613

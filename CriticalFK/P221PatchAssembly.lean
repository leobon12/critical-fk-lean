import CriticalFK.P221UsedReadouts

/-! Compact-cover assembly uses finitely many buffered patches. Exterior
connectivity is assembled across the union of the patches, not just within
each patch separately. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221

theorem finite_restrictions_union {X I T : Type*} [Finite I]
    (D : T → Set X) (O : I → Set X)
    (hf : ∀ i, (range (fun t => D t ∩ O i)).Finite) :
    (range (fun t => D t ∩ ⋃ i, O i)).Finite := by
  have hjoint : (range (fun t i => D t ∩ O i)).Finite := by
    apply (Set.Finite.pi' hf).subset
    rintro _ ⟨t, rfl⟩ i
    exact mem_range_self t
  apply (hjoint.image (fun f : I → Set X => ⋃ i, f i)).subset
  rintro _ ⟨t, rfl⟩
  refine ⟨_, ⟨t, rfl⟩, ?_⟩
  exact (inter_iUnion _ _).symm

theorem finite_function_restrictions_union {X I T L : Type*} [Finite I]
    (D : T → L → Set X) (O : I → Set X)
    (hf : ∀ i, (range (fun t k => D t k ∩ O i)).Finite) :
    (range (fun t k => D t k ∩ ⋃ i, O i)).Finite := by
  have hjoint : (range (fun t i k => D t k ∩ O i)).Finite := by
    apply (Set.Finite.pi' hf).subset
    rintro _ ⟨t, rfl⟩ i
    exact mem_range_self t
  apply (hjoint.image (fun f : I → L → Set X => fun k => ⋃ i, f i k)).subset
  rintro _ ⟨t, rfl⟩
  refine ⟨_, ⟨t, rfl⟩, funext fun k => ?_⟩
  exact (inter_iUnion _ _).symm

/-- A local component that is internal to one patch is also internal to
the union. Thus every exterior passage through an inner patch is witnessed
by one of that patch's finitely many exterior passages. -/
theorem finite_external_passages_union {X I : Type*}
    [TopologicalSpace X] [LocallyConnectedSpace X] [Finite I]
    (D : Set X) (V B : I → Set X)
    (hVB : ∀ i, V i ⊆ B i)
    (ho : ∀ i, IsOpen (D ∩ B i))
    (hf : ∀ i, (connectedComponentIn (D ∩ B i) ''
      {x ∈ (D ∩ B i) ∩ V i |
        ¬ closure (connectedComponentIn (D ∩ B i) x) ⊆ B i}).Finite) :
    let A := D ∩ ⋃ i, B i
    (connectedComponentIn A ''
      {x ∈ A ∩ ⋃ i, V i |
        ¬ closure (connectedComponentIn A x) ⊆ ⋃ i, B i}).Finite := by
  let A := D ∩ ⋃ i, B i
  rcases isEmpty_or_nonempty X with hX | hX
  · let := hX
    exact Set.toFinite _
  let := hX
  let pick (E : Set X) : X := Classical.epsilon (fun x => x ∈ E)
  let F (i : I) := connectedComponentIn (D ∩ B i) ''
    {x ∈ (D ∩ B i) ∩ V i |
      ¬ closure (connectedComponentIn (D ∩ B i) x) ⊆ B i}
  apply ((Set.finite_iUnion hf).image
    (fun E : Set X => connectedComponentIn A (pick E))).subset
  rintro _ ⟨x, ⟨⟨hxA, hxV⟩, hc⟩, rfl⟩
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hxV
  have hx : x ∈ D ∩ B i := ⟨hxA.1, hVB i hxi⟩
  have hAi : A ∩ B i = D ∩ B i := by
    ext y
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, mem_iUnion.mpr ⟨i, h.2⟩⟩, h.2⟩⟩
  have hci : ¬ closure (connectedComponentIn (D ∩ B i) x) ⊆ B i := by
    intro hi
    have he := internal_component_eq (D ∩ B i) A (B i) (ho i) hAi hx hi
    exact hc (he.symm ▸ hi.trans (subset_iUnion B i))
  let E := connectedComponentIn (D ∩ B i) x
  have hE : E ∈ F i := ⟨x, ⟨⟨hx, hxi⟩, hci⟩, rfl⟩
  have hp : pick E ∈ E := Classical.epsilon_spec (show E.Nonempty from
    ⟨x, mem_connectedComponentIn hx⟩)
  have hsub : D ∩ B i ⊆ A := fun y hy =>
    ⟨hy.1, mem_iUnion.mpr ⟨i, hy.2⟩⟩
  have hpA : pick E ∈ connectedComponentIn A x := connectedComponentIn_mono x hsub hp
  exact ⟨E, mem_iUnion.mpr ⟨i, hE⟩, (connectedComponentIn_eq hpA).symm⟩

end CriticalFK.P221

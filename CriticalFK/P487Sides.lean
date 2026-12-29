import CriticalFK.P170Nest
import CriticalFK.P157Inside
import CriticalFK.S08DefsPalm

/-! The image of the interior of a loop of a disk under an embedding of the disk into the sphere is one side
of the image loop. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P487
open ST3 S08

theorem interior_image {η ζ : ST3.Loop} (hη : η.trace ⊆ OnePoint.some '' Metric.ball (0 : ℂ) 1)
    {F : ℂ → ST3.Sphere} (hc : ContinuousOn F (Metric.ball 0 1)) (hi : InjOn F (Metric.ball 0 1))
    (hζ : ζ.trace = F '' {z : ℂ | OnePoint.some z ∈ η.trace})
    {U : Set ℂ} (hU : U ⊆ Metric.ball 0 1) (hUη : OnePoint.some '' U = ST3.loopInterior η)
    (hUc : IsPreconnected U) (hUn : U.Nonempty) (hUo : IsOpen (F '' U))
    (hs : IsPreconnected (ST3.loopInterior ζ)) : ∃ sd, F '' U = sideDomain ζ sd := by
  set R : Set ℂ := {z : ℂ | OnePoint.some z ∈ η.trace} with hR
  have hRb : R ⊆ Metric.ball 0 1 := fun z hz => by
    obtain ⟨w, hw, e⟩ := hη hz
    rwa [← OnePoint.coe_injective e]
  have hUR : Disjoint U R := disjoint_left.2 fun z hz hzR => by
    have h1 : OnePoint.some z ∈ ST3.loopInterior η := hUη ▸ ⟨z, hz, rfl⟩
    exact h1 (Or.inl hzR)
  have hK : IsCompact (U ∪ R) := by
    have h1 : IsOpen (connectedComponentIn η.traceᶜ (OnePoint.infty : ST3.Sphere)) :=
      (P170.trace_isClosed η).isOpen_compl.connectedComponentIn
    have h2 : (OnePoint.some : ℂ → ST3.Sphere) '' (U ∪ R) =
        (connectedComponentIn η.traceᶜ (OnePoint.infty : ST3.Sphere))ᶜ := by
      have h3 : (OnePoint.some : ℂ → ST3.Sphere) '' R = η.trace := by
        ext x; constructor
        · rintro ⟨z, hz, rfl⟩; exact hz
        · intro hx
          obtain ⟨w, hw, rfl⟩ := hη hx
          exact ⟨w, hx, rfl⟩
      rw [image_union, hUη, h3]
      ext x
      simp only [ST3.loopInterior, mem_union, mem_compl_iff, not_or]
      constructor
      · rintro (h | h)
        · exact h.2
        · exact fun h' => connectedComponentIn_subset _ _ h' h
      · intro h
        by_cases hx : x ∈ η.trace
        · exact Or.inr hx
        · exact Or.inl ⟨hx, h⟩
    have h4 : IsCompact ((OnePoint.some : ℂ → ST3.Sphere) '' (U ∪ R)) := by
      rw [h2]; exact h1.isClosed_compl.isCompact
    exact (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff).2 h4
  set V := F '' U with hV
  have hVζ : Disjoint V ζ.trace := by
    rw [hζ]
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨t, ht, e⟩
    exact disjoint_left.1 hUR hu ((hi (hRb ht) (hU hu) e) ▸ ht)
  have hcl : IsClosed (V ∪ ζ.trace) := by
    rw [hζ, hV, ← image_union]
    exact (hK.image_of_continuousOn (hc.mono (union_subset hU hRb))).isClosed
  have hVc : IsPreconnected V := hUc.image _ (hc.mono hU)
  have hsub : V ⊆ ζ.traceᶜ := fun v hv => disjoint_left.1 hVζ hv
  -- connected sets off the loop which meet `V` lie in `V`
  have key : ∀ S : Set ST3.Sphere, IsPreconnected S → S ⊆ ζ.traceᶜ → (S ∩ V).Nonempty → S ⊆ V := by
    intro S h1 h2 h3
    refine h1.subset_left_of_subset_union hUo hcl.isOpen_compl ?_ (fun x hx => ?_) h3
    · exact disjoint_left.2 fun x hx hx' => hx' (Or.inl hx)
    · by_cases hxV : x ∈ V
      · exact Or.inl hxV
      · exact Or.inr fun h => h.elim hxV (h2 hx)
  obtain ⟨v, hv⟩ : V.Nonempty := hUn.image _
  by_cases h : v ∈ connectedComponentIn ζ.traceᶜ (OnePoint.infty : ST3.Sphere)
  · refine ⟨true, subset_antisymm ?_ ?_⟩
    · change V ⊆ connectedComponentIn ζ.traceᶜ (OnePoint.infty : ST3.Sphere)
      rw [connectedComponentIn_eq h]
      exact hVc.subset_connectedComponentIn hv hsub
    · exact key _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) ⟨v, h, hv⟩
  · have hv' : v ∈ ST3.loopInterior ζ := fun h' => h'.elim (hsub hv) h
    refine ⟨false, subset_antisymm (fun x hx => ?_) ?_⟩
    · refine fun h' => h'.elim (hsub hx) fun h2 => h ?_
      rw [connectedComponentIn_eq h2]
      exact hVc.subset_connectedComponentIn hx hsub hv
    · exact key _ hs (fun x hx h' => hx (Or.inl h')) ⟨v, hv', hv⟩

#print axioms interior_image
end CriticalFK.P487

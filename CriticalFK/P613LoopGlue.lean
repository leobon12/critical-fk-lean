import CriticalFK.P613LoopMatching

/-! P613: joining the two collections and the separating loop itself. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49 ST3

theorem occurrence_trace_injective {Γ : LoopCollection} (hs : Γ.IsSimpleDisjoint) :
    Function.Injective (fun i : Occurrence Γ => (occurrenceLoop i).trace) := by
  intro i j he
  change (occurrenceLoop i).trace = (occurrenceLoop j).trace at he
  by_contra hij
  obtain ⟨z, hz⟩ := P170.trace_nonempty (occurrenceLoop i)
  exact disjoint_left.1 (hs.2 i j hij) hz (he ▸ hz)

theorem matching_of_exists {Γ Δ : LoopCollection} {U V : Set Sph} {F : SphereMap}
    (hs : Γ.IsSimpleDisjoint) (hs' : Δ.IsSimpleDisjoint) (hi : InjOn F U)
    (hf : ∀ i : InLoops Γ U, ∃ j : InLoops Δ V,
      (occurrenceLoop j.1).trace = F '' (occurrenceLoop i.1).trace)
    (hb : ∀ j : InLoops Δ V, ∃ i : InLoops Γ U,
      (occurrenceLoop j.1).trace = F '' (occurrenceLoop i.1).trace) :
    LoopMatching Γ Δ U V F := by
  choose f he using hf
  have hfI : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    apply occurrence_trace_injective hs
    apply (hi.image_eq_image_iff i.2 j.2).mp
    rw [← he i, ← he j, hij]
  have hfS : Function.Surjective f := by
    intro j
    obtain ⟨i, hi⟩ := hb j
    refine ⟨i, Subtype.ext (occurrence_trace_injective hs' ?_)⟩
    exact (he i).trans hi.symm
  exact ⟨Equiv.ofBijective f ⟨hfI, hfS⟩, he⟩

theorem matching_glue {Γ Δ : LoopCollection} {D A K B D' A' K' B' : Set Sph}
    {F : SphereMap} (hs : Γ.IsSimpleDisjoint) (hs' : Δ.IsSimpleDisjoint)
    (hi : InjOn F D) (hA : A ⊆ D) (hK : K ⊆ D) (hB : B ⊆ D)
    (hA' : A' ⊆ D') (hK' : K' ⊆ D') (hB' : B' ⊆ D')
    (hmatchA : LoopMatching Γ Δ A A' F) (hmatchB : LoopMatching Γ Δ B B' F)
    (i₀ : Occurrence Γ) (j₀ : Occurrence Δ)
    (hi₀ : (occurrenceLoop i₀).trace = K) (hj₀ : (occurrenceLoop j₀).trace = K')
    (hFK : F '' K = K')
    (hpart : ∀ i : InLoops Γ D,
      (occurrenceLoop i.1).trace ⊆ A ∨ i.1 = i₀ ∨ (occurrenceLoop i.1).trace ⊆ B)
    (hpart' : ∀ i : InLoops Δ D',
      (occurrenceLoop i.1).trace ⊆ A' ∨ i.1 = j₀ ∨ (occurrenceLoop i.1).trace ⊆ B') :
    LoopMatching Γ Δ D D' F := by
  obtain ⟨eA, heA⟩ := hmatchA
  obtain ⟨eB, heB⟩ := hmatchB
  apply matching_of_exists hs hs' hi
  · intro i
    rcases hpart i with ha | he | hb
    · exact ⟨⟨(eA ⟨i.1, ha⟩).1, (eA ⟨i.1, ha⟩).2.trans hA'⟩, heA ⟨i.1, ha⟩⟩
    · exact ⟨⟨j₀, hj₀ ▸ hK'⟩, by rw [he, hi₀, hj₀, hFK]⟩
    · exact ⟨⟨(eB ⟨i.1, hb⟩).1, (eB ⟨i.1, hb⟩).2.trans hB'⟩, heB ⟨i.1, hb⟩⟩
  · intro j
    rcases hpart' j with ha | he | hb
    · refine ⟨⟨(eA.symm ⟨j.1, ha⟩).1, (eA.symm ⟨j.1, ha⟩).2.trans hA⟩, ?_⟩
      simpa using heA (eA.symm ⟨j.1, ha⟩)
    · exact ⟨⟨i₀, hi₀ ▸ hK⟩, by rw [he, hi₀, hj₀, hFK]⟩
    · refine ⟨⟨(eB.symm ⟨j.1, hb⟩).1, (eB.symm ⟨j.1, hb⟩).2.trans hB⟩, ?_⟩
      simpa using heB (eB.symm ⟨j.1, hb⟩)

theorem loop_side {Γ : LoopCollection} (hs : Γ.IsSimpleDisjoint) (i₀ i : Occurrence Γ) :
    (occurrenceLoop i).trace ⊆ outer (occurrenceLoop i₀) ∨ i = i₀ ∨
      (occurrenceLoop i).trace ⊆ loopInterior (occurrenceLoop i₀) := by
  by_cases he : i = i₀
  · exact Or.inr (Or.inl he)
  have hd := hs.2 i i₀ he
  have hc : (occurrenceLoop i).trace ⊆ outer (occurrenceLoop i₀) ∪ loopInterior (occurrenceLoop i₀) := by
    intro z hz
    by_cases ho : z ∈ outer (occurrenceLoop i₀)
    · exact Or.inl ho
    · exact Or.inr (fun h => h.elim (disjoint_left.1 hd hz) ho)
  have ho : IsOpen (outer (occurrenceLoop i₀)) :=
    (P170.trace_isClosed _).isOpen_compl.connectedComponentIn
  rcases (P170.trace_connected _).subset_or_subset ho (P170.isOpen_inner _)
    (P170.disjoint_inner_outer _).symm hc with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem loops_split {W : Window} {Γ : LoopCollection} (hs : Γ.IsSimpleDisjoint)
    (i₀ : Occurrence Γ) {L N : Loop} (heL : occurrenceLoop i₀ = L)
    {J B : Set ℂ} (S : SplitDomain (outside W N) J (outside W L) (flat L.trace) B (flat N.trace))
    (hJ : J = flat (loopInterior L)) :
    ∀ i : InLoops Γ (pt '' outside W N),
      (occurrenceLoop i.1).trace ⊆ pt '' outside W L ∨ i.1 = i₀ ∨
      (occurrenceLoop i.1).trace ⊆ pt '' B := by
  intro i
  rcases loop_side hs i₀ i.1 with ho | he | hj
  · left
    intro z hz
    obtain ⟨w, hw, rfl⟩ := i.2 hz
    exact ⟨w, ⟨hw.1, by change pt w ∈ outer L; simpa only [heL] using ho hz⟩, rfl⟩
  · exact Or.inr (Or.inl he)
  · right; right
    intro z hz
    obtain ⟨w, hw, rfl⟩ := i.2 hz
    refine ⟨w, ?_, rfl⟩
    apply S.inner ▸ (show w ∈ outside W N ∩ J from ⟨hw, ?_⟩)
    rw [hJ]
    exact heL ▸ hj hz

#print axioms matching_glue
#print axioms loops_split
end CriticalFK.P613

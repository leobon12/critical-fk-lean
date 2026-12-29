import CriticalFK.F06ArcBridges

/-! # Joining arcs at a single endpoint -/

namespace CriticalFK.F06

open Set Function MoT.Top.Moore MoT.Pf.S01_M6

theorem arc_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {a b : X} (hA : IsArc A a b) {f : X → Y}
    (hf : Continuous f) (hi : Injective f) : IsArc (f '' A) (f a) (f b) := by
  obtain ⟨γ, hc, hiγ, h0, h1, hR⟩ := hA
  exact ⟨f ∘ γ, hf.comp hc, hi.comp hiγ, congrArg f h0, congrArg f h1,
    (range_comp f γ).trans (congrArg (image f) hR)⟩

/-- Concatenation preserves embeddedness when the arcs meet only at the common end. -/
theorem arc_union {X : Type*} [TopologicalSpace X] {A B : Set X} {a b c : X}
    (hA : IsArc A a b) (hB : IsArc B b c) (hAB : A ∩ B ⊆ {b}) :
    IsArc (A ∪ B) a c := by
  obtain ⟨γ, hcγ, hiγ, h0γ, h1γ, hRγ⟩ := hA
  obtain ⟨η, hcη, hiη, h0η, h1η, hRη⟩ := hB
  let P : Path a b := ⟨⟨γ, hcγ⟩, h0γ, h1γ⟩
  let Q : Path b c := ⟨⟨η, hcη⟩, h0η, h1η⟩
  have hPQ : range P ∩ range Q ⊆ {b} := by change range γ ∩ range η ⊆ {b}; rwa [hRγ, hRη]
  have hinj := (tame_trans (Γ := univ) P Q hiγ hiη hPQ
    (tameMap_of_interior (Or.inl (subset_univ _)))
    (tameMap_of_interior (Or.inl (subset_univ _)))).1
  refine ⟨P.trans Q, (P.trans Q).continuous, hinj, (P.trans Q).source,
    (P.trans Q).target, ?_⟩
  rw [Path.trans_range]
  exact congrArg₂ (· ∪ ·) hRγ hRη

end CriticalFK.F06

import CriticalFK.P615Inner
import CriticalFK.P615Same
import CriticalFK.P170Loops

/-! P615, measurability 1: tools for families of charts. A family with a Borel graph is measurable (Lusin and Souslin). -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric IGBlueprint
namespace CriticalFK.P615
open CriticalFK.S49 LQGMetric.JordanMap InteractingSLE.WangWu
open ST3 (Loop loopInterior)

/-- The function whose graph is a Borel set: it is measurable on its Borel domain. -/
theorem graph_measurable {X E Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Y] [Nonempty Y] {G : Set (X × E)} (hG : MeasurableSet G)
    (hu : ∀ x e e', (x, e) ∈ G → (x, e') ∈ G → e = e') (F : X × E → Y) (hF : Measurable F) :
    MeasurableSet (Prod.fst '' G) ∧ ∃ f : X → Y, Measurable f ∧ ∀ x e, (x, e) ∈ G → f x = F (x, e) := by
  have hi : InjOn (Prod.fst : X × E → X) G := by
    rintro ⟨x, e⟩ h ⟨x', e'⟩ h' (rfl : x = x')
    rw [hu x e e' h h']
  have hA := hG.image_of_measurable_injOn measurable_fst hi
  refine ⟨hA, ?_⟩
  obtain ⟨y0⟩ := (inferInstance : Nonempty Y)
  classical
  refine ⟨fun x => if h : ∃ e, (x, e) ∈ G then F (x, h.choose) else y0, ?_, fun x e h => ?_⟩
  · intro B hB
    have h1 : (fun x => if h : ∃ e, (x, e) ∈ G then F (x, h.choose) else y0) ⁻¹' B =
        Prod.fst '' (G ∩ F ⁻¹' B) ∪ ((Prod.fst '' G)ᶜ ∩ {_x | y0 ∈ B}) := by
      ext x
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
      by_cases h : ∃ e, (x, e) ∈ G
      · rw [dif_pos h]
        have h2 : x ∈ Prod.fst '' G := ⟨_, h.choose_spec, rfl⟩
        constructor
        · intro hb; exact Or.inl ⟨(x, h.choose), ⟨h.choose_spec, hb⟩, rfl⟩
        · rintro (⟨⟨x', e⟩, ⟨hg, hb⟩, rfl⟩ | h3)
          · rw [hu _ _ _ h.choose_spec hg]; exact hb
          · exact absurd h2 h3.1
      · rw [dif_neg h]
        have h2 : x ∉ Prod.fst '' G := by rintro ⟨⟨x', e⟩, hg, rfl⟩; exact h ⟨e, hg⟩
        constructor
        · intro hb; exact Or.inr ⟨h2, hb⟩
        · rintro (⟨⟨x', e⟩, ⟨hg, -⟩, rfl⟩ | h3)
          · exact absurd ⟨e, hg⟩ h
          · exact h3.2
    rw [h1]
    exact ((hG.inter (hF hB)).image_of_measurable_injOn measurable_fst (hi.mono inter_subset_left)).union
      (hA.compl.inter (MeasurableSet.const _))
  · have h' : ∃ e, (x, e) ∈ G := ⟨e, h⟩
    show (if h : ∃ e, (x, e) ∈ G then F (x, h.choose) else y0) = _
    rw [dif_pos h', hu _ _ _ h'.choose_spec h]

end CriticalFK.P615

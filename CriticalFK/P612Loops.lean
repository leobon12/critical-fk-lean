import CriticalFK.S49DefsCut
import CriticalFK.P209Sides

/-! P612: uniqueness of the loop collection read through a fixed injective chart. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P612
open ST3 (LoopCollection Loop Occurrence occurrenceLoop)

theorem collection_eq_of_equiv {Γ Δ : LoopCollection} (e : Occurrence Γ ≃ Occurrence Δ)
    (he : ∀ i, occurrenceLoop (e i) = occurrenceLoop i) : Γ = Δ := by
  let E : (univ : Set (Occurrence Γ)) ≃ (univ : Set (Occurrence Δ)) :=
    (Equiv.Set.univ _).trans (e.trans (Equiv.Set.univ _).symm)
  have hM : ST3.EpsilonMatching 0 Γ Δ := by
    refine ⟨⟨univ, univ, E⟩, ?_, ?_, ?_⟩
    · intro i
      change ST3.dLoop (occurrenceLoop i.1) (occurrenceLoop (e i.1)) ≤ 0
      rw [he, ST3.dLoop_properties.1]
    · intro i hi; exact (hi (mem_univ i)).elim
    · intro i hi; exact (hi (mem_univ i)).elim
  exact ST3.collectionDist_properties.2.2.2 Γ Δ
    (le_antisymm (P12.epsilon_dist_le 0 le_rfl Γ Δ hM) (show 0 ≤ dist Γ Δ from dist_nonneg))

/-- Multiplicities as well as traces are determined by `LoopsBy`. -/
theorem loopsBy_unique {F : SphereMap} {A U : Set Sph} {Γ Δ Δ' : LoopCollection}
    (hF : InjOn F A) (h : S49.LoopsBy F A U Γ Δ) (h' : S49.LoopsBy F A U Γ Δ') :
    Δ = Δ' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  let f := e.trans e'.symm
  apply collection_eq_of_equiv f
  intro i
  apply P209.loop_eq_of_trace_eq (he' (f i)).1 (he i).1
  have him : F '' (occurrenceLoop (f i)).trace = F '' (occurrenceLoop i).trace := by
    rw [← (he' (f i)).2.2, ← (he i).2.2]
    have hf : e' (f i) = e i := e'.apply_symm_apply (e i)
    rw [hf]
  apply Subset.antisymm
  · intro z hz
    obtain ⟨w, hw, hwz⟩ := him ▸ mem_image_of_mem F hz
    exact hF ((he i).2.1 hw) ((he' (f i)).2.1 hz) hwz ▸ hw
  · intro z hz
    obtain ⟨w, hw, hwz⟩ := him.symm ▸ mem_image_of_mem F hz
    exact hF ((he' (f i)).2.1 hw) ((he i).2.1 hz) hwz ▸ hw

/-- A chart can be replaced by another which agrees on the source of the loops. -/
theorem loopsBy_congr {F G : SphereMap} {A U : Set Sph} {Γ Δ : LoopCollection}
    (hFG : EqOn F G A) (h : S49.LoopsBy F A U Γ Δ) : S49.LoopsBy G A U Γ Δ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun i => ⟨(he i).1, (he i).2.1, ?_⟩⟩
  exact (he i).2.2.trans ((hFG.mono (he i).2.1).image_eq)

end CriticalFK.P612

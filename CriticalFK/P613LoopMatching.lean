import CriticalFK.P613Data
import CriticalFK.P612SphereLoops

/-! P613: matching all occurrences through common charts. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49 ST3

abbrev InLoops (Γ : LoopCollection) (U : Set Sph) :=
  {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ U}

def LoopMatching (Γ Δ : LoopCollection) (U V : Set Sph) (F : SphereMap) : Prop :=
  ∃ e : InLoops Γ U ≃ InLoops Δ V,
    ∀ i, (occurrenceLoop (e i).1).trace = F '' (occurrenceLoop i.1).trace

theorem matching_common {Γ Γ' Δ : LoopCollection} {A U U' : Set Sph} {a b f : SphereMap}
    (ha : LoopsBy a A U Γ Δ) (hb : LoopsBy b A U' Γ' Δ)
    (he : EqOn (f ∘ a) b A) : LoopMatching Γ Γ' U U' f := by
  obtain ⟨e, heA⟩ := ha
  obtain ⟨e', heB⟩ := hb
  refine ⟨e.symm.trans e', fun i => ?_⟩
  change (occurrenceLoop (e' (e.symm i)).1).trace = _
  rw [(heB (e.symm i)).2.2, ← e.apply_symm_apply i, (heA (e.symm i)).2.2]
  rw [← image_comp, e.symm_apply_apply]
  exact (image_congr (he.mono (heA (e.symm i)).2.1)).symm

theorem matching_comp {Γ Δ Θ : LoopCollection} {U V W : Set Sph} {F G : SphereMap}
    (h : LoopMatching Γ Δ U V F) (h' : LoopMatching Δ Θ V W G) :
    LoopMatching Γ Θ U W (G ∘ F) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e.trans e', fun i => ?_⟩
  change (occurrenceLoop (e' (e i)).1).trace = _
  rw [he', he, image_comp]

theorem matching_congr {Γ Δ : LoopCollection} {U V : Set Sph} {F G : SphereMap}
    (h : LoopMatching Γ Δ U V F) (he : EqOn F G U) : LoopMatching Γ Δ U V G := by
  obtain ⟨e, hh⟩ := h
  exact ⟨e, fun i => (hh i).trans (image_congr (he.mono i.2))⟩

theorem matching_restrict_chart {Γ Δ : LoopCollection} {A U V : Set Sph} {a : SphereMap}
    (ha : LoopsBy a A U Γ Δ) (hi : InjOn a A) (hmap : MapsTo a A U) (hV : V ⊆ A) :
    LoopMatching Δ Γ V (a '' V) a := by
  obtain ⟨e, he⟩ := ha
  have hiff (i : Occurrence Δ) :
      (occurrenceLoop i).trace ⊆ V ↔ (occurrenceLoop (e i).1).trace ⊆ a '' V := by
    rw [(he i).2.2]
    constructor
    · exact image_mono
    · intro hs z hz
      obtain ⟨w, hw, hwz⟩ := hs (mem_image_of_mem a hz)
      exact hi (hV hw) ((he i).2.1 hz) hwz ▸ hw
  let e₁ := e.subtypeEquiv (p := fun i => (occurrenceLoop i).trace ⊆ V)
    (q := fun j => (occurrenceLoop j.1).trace ⊆ a '' V) hiff
  let e₂ : {j : InLoops Γ U // (occurrenceLoop j.1).trace ⊆ a '' V} ≃ InLoops Γ (a '' V) :=
    ⟨fun j => ⟨j.1.1, j.2⟩,
      fun j => ⟨⟨j.1, j.2.trans (image_subset_iff.mpr (hmap.mono_left hV))⟩, j.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact ⟨e₁.trans e₂, fun i => (he i.1).2.2⟩

theorem matching_inverse {Γ Δ : LoopCollection} {U V : Set Sph} {F G : SphereMap}
    (h : LoopMatching Γ Δ U V F) (he : EqOn (G ∘ F) id U) :
    LoopMatching Δ Γ V U G := by
  obtain ⟨e, hh⟩ := h
  refine ⟨e.symm, fun j => ?_⟩
  have hj := hh (e.symm j)
  rw [e.apply_symm_apply] at hj
  rw [hj, ← image_comp, image_congr (he.mono (e.symm j).2), image_id]

theorem matching_unique {Γ Δ Δ' : LoopCollection} {U A : Set Sph} {F : SphereMap}
    (h : LoopsBy F A U Γ Δ) (h' : LoopsBy F A U Γ Δ') (hi : InjOn F A) : Δ = Δ' :=
  P612.loopsBy_unique hi h h'

#print axioms matching_restrict_chart
end CriticalFK.P613

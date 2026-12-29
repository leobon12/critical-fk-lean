import CriticalFK.P209Sides
import CriticalFK.P612SphereLoops

/-! P612: a closed hole is determined by its Jordan boundary and its two sides. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT
namespace CriticalFK.P612
open ST3 S49

theorem twoSides_loop {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) :
    P209.TwoSides L.trace (loopInterior L) (outer L) := by
  obtain ⟨A, B, H⟩ := P209.exists_twoSides hs hp
  have orient {A B : Set Sph} (H : P209.TwoSides L.trace A B) (hB : pole ∈ B) :
      P209.TwoSides L.trace (loopInterior L) (outer L) := by
    have heB : B = outer L := (H.symm.compA hB).symm
    have heA : A = loopInterior L := by
      ext z
      change z ∈ A ↔ z ∉ L.trace ∪ outer L
      rw [← heB, mem_union, not_or]
      constructor
      · intro h
        exact ⟨fun ht => H.disjA.le_bot ⟨h, ht⟩, fun hb => H.disj.le_bot ⟨h, hb⟩⟩
      · rintro ⟨ht, hb⟩
        exact (show z ∈ A ∪ B from H.union ▸ ht).resolve_right hb
    rwa [heA, heB] at H
  rcases (show pole ∈ A ∪ B from H.union ▸ hp) with ha | hb
  · exact orient H.symm ha
  · exact orient H hb

theorem closed_hole_of_twoSides {T A B C : Set Sph} (H : P209.TwoSides T A B)
    (hC : IsClosed C) (hfr : frontier C = T)
    (ha : (A ∩ interior C).Nonempty) (hb : (B ∩ Cᶜ).Nonempty) : C = closure A := by
  have hAi : A ⊆ interior C := by
    apply H.connA.isPreconnected.subset_of_closure_inter_subset isOpen_interior ha
    rintro z ⟨hz, hza⟩
    by_contra hn
    have hzC : z ∈ C := hC.closure_subset_iff.2 interior_subset hz
    have ht : z ∈ T := hfr ▸ (show z ∈ frontier C from
      ⟨subset_closure hzC, hn⟩)
    exact H.disjA.le_bot ⟨hza, ht⟩
  have hBc : B ⊆ Cᶜ := by
    apply H.connB.isPreconnected.subset_of_closure_inter_subset hC.isOpen_compl hb
    rintro z ⟨hz, hzb⟩
    by_contra hn
    have hzC : z ∈ C := not_not.1 hn
    have ht : z ∈ T := by
      rw [← hfr, frontier_eq_closure_inter_closure]
      exact ⟨subset_closure hzC, hz⟩
    exact H.symm.disjA.le_bot ⟨hzb, ht⟩
  apply Subset.antisymm
  · intro z hz
    rw [H.closureA]
    by_cases ht : z ∈ T
    · exact Or.inr ht
    · exact Or.inl ((show z ∈ A ∪ B from H.union ▸ ht).resolve_right
        (fun hb => hBc hb hz))
  · exact hC.closure_subset_iff.2 (hAi.trans interior_subset)

theorem frontier_pt_compact {K : Set ℂ} (hc : IsCompact K) :
    frontier (pt '' K) = pt '' frontier K := by
  have he := OnePoint.isOpenMap_coe.preimage_frontier_eq_frontier_preimage
    OnePoint.continuous_coe (pt '' K)
  have hi : pt ⁻¹' (pt '' K) = K := preimage_image_eq K OnePoint.coe_injective
  change pt ⁻¹' frontier (pt '' K) = frontier (pt ⁻¹' (pt '' K)) at he
  rw [hi] at he
  ext z
  induction z using OnePoint.rec with
  | infty =>
      constructor
      · intro hz
        have hh := frontier_subset_closure hz
        have hcl : closure (pt '' K) = pt '' K := (hc.image OnePoint.continuous_coe).isClosed.closure_eq
        rw [hcl] at hh
        obtain ⟨w, _, hew⟩ := hh
        exact (OnePoint.coe_ne_infty w hew).elim
      · rintro ⟨w, _, hew⟩
        exact (OnePoint.coe_ne_infty w hew).elim
  | coe z =>
      change z ∈ pt ⁻¹' frontier (pt '' K) ↔ pt z ∈ pt '' frontier K
      rw [he, pt_mem_image]

end CriticalFK.P612

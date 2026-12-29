import CriticalFK.F06FaceUniqueness
import CriticalFK.F06ArcFaceExclusion

/-! # Two recovered faces cover a neighborhood of their shared edge -/

namespace CriticalFK.F06

open Set Topology MoT.Top.Moore MoT.Pf.S01_M4

/-- In a theta configuration, the two faces on the respective sides of the middle arc
cover a neighborhood of every non-endpoint of that arc. This is the local coverage step
for recovered grid faces. -/
theorem theta_faces_cover_edge {X : Type*} [TopologicalSpace X] (h : SphereLike X)
    {A B C F G : Set X} {p q : X}
    (hA : IsArc A p q) (hB : IsArc B p q) (hC : IsArc C p q)
    (hAB : A ∩ B = {p, q}) (hAC : A ∩ C = {p, q}) (hBC : B ∩ C = {p, q})
    (hF : IsFace F) (hG : IsFace G) (hFf : frontier F = A ∪ C) (hGf : frontier G = B ∪ C)
    (hFB : Disjoint F B) (hGA : Disjoint G A) :
    C \ {p, q} ⊆ interior (closure F ∪ closure G) := by
  have := h.metrizable
  let := TopologicalSpace.metrizableSpaceMetric X
  have hJ : IsSCC (A ∪ B) := MoT.Pf.S01_M4de.isSCC_union hA hB hAB
  have hCJ : C \ {p, q} ⊆ (A ∪ B)ᶜ := by
    intro x hx hxJ
    rcases hxJ with hxA | hxB
    · exact hx.2 (hAC ▸ ⟨hxA, hx.1⟩)
    · exact hx.2 (hBC ▸ ⟨hxB, hx.1⟩)
  obtain ⟨c, hc⟩ := interior_nonempty_of_isArc hC
  let W := connectedComponentIn (A ∪ B)ᶜ c
  have hCW : C \ {p, q} ⊆ W :=
    (arc_sdiff_ends_preconnected hC).subset_connectedComponentIn hc hCJ
  obtain ⟨hW, hWf⟩ := face_component h hJ (hCJ hc)
  have hcut : IsCrosscut W C p q := by
    refine ⟨arc_endpoints_ne hC, hC, ?_, ?_, hCW⟩
    · rw [hWf]; exact Or.inl (ends_mem_of_isArc hA).1
    · rw [hWf]; exact Or.inl (ends_mem_of_isArc hA).2
  obtain ⟨U, V, J₁, J₂, hU, hV, hUV, hsplit, hJ₁, hJ₂, hJs, hJi, hUf, hVf⟩ :=
    MoT.Pf.S01_M4de.SphereLike.theta h hW hcut
  have hmatch := MoT.Pf.S01_M9.arcs_match hJ₁ hJ₂ hA hB hAB (hJs.trans hWf)
  have main : ∀ U V, IsFace U → IsFace V → W \ C = U ∪ V →
      frontier U = A ∪ C → frontier V = B ∪ C →
      C \ {p, q} ⊆ interior (closure F ∪ closure G) := by
    intro U V hU hV hsplit hUf hVf
    have hUW : U ⊆ W := fun x hx => (hsplit.symm ▸ Or.inl hx : x ∈ W \ C).1
    have hVW : V ⊆ W := fun x hx => (hsplit.symm ▸ Or.inr hx : x ∈ W \ C).1
    obtain ⟨a, ha⟩ := interior_nonempty_of_isArc hA
    obtain ⟨b, hb⟩ := interior_nonempty_of_isArc hB
    have hbAC : b ∉ A ∪ C := by
      rintro (hbA | hbC)
      · exact hb.2 (hAB ▸ ⟨hbA, hb.1⟩)
      · exact hb.2 (hBC ▸ ⟨hb.1, hbC⟩)
    have haBC : a ∉ B ∪ C := by
      rintro (haB | haC)
      · exact ha.2 (hAB ▸ ⟨ha.1, haB⟩)
      · exact ha.2 (hAC ▸ ⟨ha.1, haC⟩)
    have hFU : F = U := face_eq_of_frontier_eq_of_exterior h hF hU
      (hFf.trans hUf.symm) (hFf.symm ▸ hbAC)
      (fun hbF => disjoint_left.1 hFB hbF hb.1)
      (fun hbU => connectedComponentIn_subset (A ∪ B)ᶜ c (hUW hbU) (Or.inr hb.1))
    have hGV : G = V := face_eq_of_frontier_eq_of_exterior h hG hV
      (hGf.trans hVf.symm) (hGf.symm ▸ haBC)
      (fun haG => disjoint_left.1 hGA haG ha.1)
      (fun haV => connectedComponentIn_subset (A ∪ B)ᶜ c (hVW haV) (Or.inl ha.1))
    rw [hFU, hGV]
    refine hCW.trans (interior_maximal ?_ hW.1)
    intro x hx
    by_cases hxC : x ∈ C
    · exact Or.inl (frontier_subset_closure (hUf.symm ▸ Or.inr hxC))
    · exact (hsplit ▸ ⟨hx, hxC⟩ : x ∈ U ∪ V).imp
        (fun hxU => subset_closure hxU) (fun hxV => subset_closure hxV)
  rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact main U V hU hV hsplit hUf hVf
  · exact main V U hV hU (hsplit.trans (union_comm _ _)) hVf hUf

end CriticalFK.F06

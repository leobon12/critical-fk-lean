import CriticalFK.F06ThetaCoverage

/-! # Coverage along a shared boundary arc -/

namespace CriticalFK.F06

open Set MoT.Top.Moore MoT.Pf.S01_M4

theorem complement_arc_in_circle {X : Type*} [TopologicalSpace X] [T2Space X]
    {J C : Set X} {p q : X} (hJ : IsSCC J) (hC : IsArc C p q) (hCJ : C ⊆ J) :
    ∃ A, IsArc A p q ∧ J = A ∪ C ∧ A ∩ C = {p, q} := by
  obtain ⟨A, B, hA, hB, hu, hi⟩ := exists_two_arcs hJ
    (hCJ (ends_mem_of_isArc hC).1) (hCJ (ends_mem_of_isArc hC).2) (arc_endpoints_ne hC)
  have he := MoT.Pf.S01_M9.arc_eq_or hC hA hB hi (hu.symm ▸ hCJ)
  rcases he with rfl | rfl
  · exact ⟨B, hB, hu.symm.trans (union_comm _ _), (inter_comm _ _).trans hi⟩
  · exact ⟨A, hA, hu.symm, hi⟩

/-- When two graph faces share a boundary arc, their closures cover a neighborhood of
each interior point of that arc. This allows a shared side consisting of several edges,
as happens where a corner cell meets the exterior face of a rectangular grid. -/
theorem faces_cover_shared_arc {X : Type*} [TopologicalSpace X] (h : SphereLike X)
    {F G C : Set X} {p q : X} (hF : IsFace F) (hG : IsFace G) (hC : IsArc C p q)
    (hinter : frontier F ∩ frontier G = C)
    (hFG : Disjoint F (frontier G)) (hGF : Disjoint G (frontier F)) :
    C \ {p, q} ⊆ interior (closure F ∪ closure G) := by
  have := h.metrizable
  let := TopologicalSpace.metrizableSpaceMetric X
  have hCF : C ⊆ frontier F := hinter ▸ inter_subset_left
  have hCG : C ⊆ frontier G := hinter ▸ inter_subset_right
  obtain ⟨A, hA, hAf, hAC⟩ := complement_arc_in_circle hF.2.2 hC hCF
  obtain ⟨B, hB, hBf, hBC⟩ := complement_arc_in_circle hG.2.2 hC hCG
  have hAB : A ∩ B = {p, q} := by
    apply Subset.antisymm
    · intro x hx
      have hxC : x ∈ C := hinter ▸ ⟨hAf.symm ▸ Or.inl hx.1, hBf.symm ▸ Or.inl hx.2⟩
      exact hAC ▸ ⟨hx.1, hxC⟩
    · rintro x (rfl | rfl)
      · exact ⟨(ends_mem_of_isArc hA).1, (ends_mem_of_isArc hB).1⟩
      · exact ⟨(ends_mem_of_isArc hA).2, (ends_mem_of_isArc hB).2⟩
  exact theta_faces_cover_edge h hA hB hC hAB hAC hBC hF hG hAf hBf
    (hFG.mono_right (hBf.symm ▸ subset_union_left))
    (hGF.mono_right (hAf.symm ▸ subset_union_left))

end CriticalFK.F06

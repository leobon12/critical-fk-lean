import MoT.Pf.S01_M9

/-! # Choosing one side of a Jordan curve by an exterior point -/

namespace CriticalFK.F06

open Set MoT.Top.Moore MoT.Pf.S01_M4

theorem face_eq_of_frontier_eq_of_meet {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsFace U) (hV : IsFace V)
    (hf : frontier U = frontier V) (hne : (U ∩ V).Nonempty) : U = V := by
  have hdU : Disjoint U (frontier V) := by
    rw [← hf, hU.1.frontier_eq]
    exact disjoint_sdiff_right
  have hdV : Disjoint V (frontier U) := by
    rw [hf, hV.1.frontier_eq]
    exact disjoint_sdiff_right
  exact (subset_of_disjoint_frontier hV.1 hU.2.1.isPreconnected hdU hne).antisymm
    (subset_of_disjoint_frontier hU.1 hV.2.1.isPreconnected hdV (by rwa [inter_comm]))

/-- A Jordan face is uniquely specified by its boundary and a point on the other side. -/
theorem face_eq_of_frontier_eq_of_exterior {X : Type*} [TopologicalSpace X]
    (h : SphereLike X) {U V : Set X} (hU : IsFace U) (hV : IsFace V)
    (hf : frontier U = frontier V) {b : X} (hb : b ∉ frontier U)
    (hbU : b ∉ U) (hbV : b ∉ V) : U = V := by
  obtain ⟨W, hW, hWf, hd, hcov⟩ := MoT.Pf.S01_M9.face_other h hU
  have hbW : b ∈ W := (hcov ▸ hb : b ∈ U ∪ W).resolve_left hbU
  obtain ⟨v, hv⟩ := hV.2.1.nonempty
  have hvf : v ∉ frontier U := by
    rw [hf, hV.1.frontier_eq]
    exact fun hvf => hvf.2 hv
  rcases (hcov ▸ hvf : v ∈ U ∪ W) with hvU | hvW
  · exact face_eq_of_frontier_eq_of_meet hU hV hf ⟨v, hvU, hv⟩
  · have he : V = W := face_eq_of_frontier_eq_of_meet hV hW
      (hf.symm.trans hWf.symm) ⟨v, hv, hvW⟩
    exact (hbV (he.symm ▸ hbW)).elim

end CriticalFK.F06

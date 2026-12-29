import CriticalFK.F06EmbeddedDisk
import MoT.Pf.S01_M9
import Mathlib.Analysis.Convex.GaugeRescale

/-! # Rectangular and other convex faces in a sphere chart -/

namespace CriticalFK.F06

open Set Metric Topology MoT.Top.Moore

theorem isFace_embedded_convex {X : Type*} [TopologicalSpace X] [T2Space X]
    {ψ : ℂ → X} (hψ : IsOpenEmbedding ψ) {U : Set ℂ} (hU : IsOpen U)
    (hc : Convex ℝ U) (hb : Bornology.IsBounded U) (hne : U.Nonempty) :
    IsFace (ψ '' U) := by
  obtain ⟨E, hEU, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hc (hU.interior_eq.symm ▸ hne) hb
  rw [hU.interior_eq] at hEU
  have he : E.symm '' ball (0 : ℂ) 1 = U := by
    rw [← hEU]
    exact E.toEquiv.symm_image_image U
  have him : (ψ ∘ E.symm) '' ball (0 : ℂ) 1 = ψ '' U := by rw [image_comp, he]
  exact him ▸ isFace_embedded_ball (hψ.comp E.symm.isOpenEmbedding) zero_lt_one

/-- The complement of an open Jordan face is the closure of the other face, hence is
connected. These complements are the exterior compact sets in the lift argument. -/
theorem isConnected_compl_face {X : Type*} [TopologicalSpace X] (h : SphereLike X)
    {W : Set X} (hW : IsFace W) : IsConnected Wᶜ := by
  obtain ⟨V, hV, hVf, hd, hcov⟩ := MoT.Pf.S01_M9.face_other h hW
  have he : closure V = Wᶜ := by
    rw [closure_eq_self_union_frontier, hVf]
    apply Subset.antisymm
    · rintro x (hx | hx)
      · exact fun hxW => disjoint_left.1 hd hxW hx
      · rw [hW.1.frontier_eq] at hx
        exact hx.2
    · intro x hx
      by_cases hxf : x ∈ frontier W
      · exact Or.inr hxf
      · exact Or.inl ((hcov ▸ hxf : x ∈ W ∪ V).resolve_left hx)
  exact he ▸ hV.2.1.closure

end CriticalFK.F06

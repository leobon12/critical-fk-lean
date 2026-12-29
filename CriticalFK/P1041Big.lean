import CriticalFK.P609Main

/-! P1041: an injective chart of a compact set does not make large sets small. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT

namespace CriticalFK.P1041
open ST3 (Sphere)

/-- Large sets have large images under an injective continuous map of a compact set. -/
theorem big_image {f : SphereMap} (hc : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ S ⊆ closure half, ε < Metric.diam (S : Set Sphere) → δ < Metric.diam (f '' S : Set Sphere) := by
  have hK : IsCompact (closure half : Set Sphere) := P609.cl_compact
  let C : Set (Sphere × Sphere) := (closure half ×ˢ closure half) ∩ {p | ε ≤ dist p.1 p.2}
  have hC : IsCompact C := (hK.prod hK).inter_right (isClosed_le continuous_const continuous_dist)
  have key : ∃ δ > 0, ∀ x ∈ closure half, ∀ y ∈ closure half, ε ≤ dist (x : Sphere) y → δ ≤ dist (f x : Sphere) (f y) := by
    rcases C.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun x hx y hy h => absurd (show (x, y) ∈ C from ⟨⟨hx, hy⟩, h⟩) (by rw [h0]; exact id)⟩
    · have hg : ContinuousOn (fun p : Sphere × Sphere => dist (f p.1 : Sphere) (f p.2)) C :=
        continuous_dist.comp_continuousOn
          ((hc.comp continuousOn_fst fun p hp => hp.1.1).prodMk (hc.comp continuousOn_snd fun p hp => hp.1.2))
      obtain ⟨p, hp, hm⟩ := hC.exists_isMinOn h0 hg
      refine ⟨_, dist_pos.2 fun h => ?_, fun x hx y hy h => hm (show (x, y) ∈ C from ⟨⟨hx, hy⟩, h⟩)⟩
      have h1 : p.1 = p.2 := hi hp.1.1 hp.1.2 h
      have h2 : ε ≤ dist p.1 p.2 := hp.2
      rw [h1, dist_self] at h2
      exact absurd hε (not_lt.2 h2)
  obtain ⟨δ, hδ, h⟩ := key
  refine ⟨δ / 2, half_pos hδ, fun S hS hd => ?_⟩
  by_contra hn
  refine absurd hd (not_lt.2 (Metric.diam_le_of_forall_dist_le hε.le fun x hx y hy => ?_))
  by_contra hxy
  have h1 := h x (hS hx) y (hS hy) (not_le.1 hxy).le
  have h2 : dist (f x : Sphere) (f y) ≤ Metric.diam (f '' S : Set Sphere) :=
    Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _)) (mem_image_of_mem f hx) (mem_image_of_mem f hy)
  linarith [not_lt.1 hn]

end CriticalFK.P1041

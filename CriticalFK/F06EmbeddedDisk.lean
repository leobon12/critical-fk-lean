import CriticalFK.F06PlanarDisk
import MoT.TopMoore

/-! # The faces and boundaries of the source disks -/

namespace CriticalFK.F06

open Set Metric Topology MoT.Top.Moore

theorem closure_embedded_ball {X : Type*} [TopologicalSpace X] [T2Space X]
    {ψ : ℂ → X} (hψ : IsOpenEmbedding ψ) {r : ℝ} (hr : 0 < r) :
    closure (ψ '' ball 0 r) = ψ '' closedBall 0 r := by
  apply Subset.antisymm
  · exact closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image hψ.continuous).isClosed
  · rw [← closure_ball (0 : ℂ) hr.ne']
    exact image_closure_subset_closure_image hψ.continuous

theorem frontier_embedded_ball {X : Type*} [TopologicalSpace X] [T2Space X]
    {ψ : ℂ → X} (hψ : IsOpenEmbedding ψ) {r : ℝ} (hr : 0 < r) :
    frontier (ψ '' ball 0 r) = ψ '' sphere 0 r := by
  rw [(hψ.isOpenMap _ isOpen_ball).frontier_eq, closure_embedded_ball hψ hr,
    ← image_sdiff hψ.injective, closedBall_sdiff_ball]

theorem interior_embedded_closedBall {X : Type*} [TopologicalSpace X]
    {ψ : ℂ → X} (hψ : IsOpenEmbedding ψ) {r : ℝ} (hr : 0 < r) :
    interior (ψ '' closedBall 0 r) = ψ '' ball 0 r := by
  have he : ψ ⁻¹' interior (ψ '' closedBall 0 r) = ball 0 r := by
    rw [hψ.isOpenMap.preimage_interior_eq_interior_preimage hψ.continuous,
      preimage_image_eq _ hψ.injective, interior_closedBall (0 : ℂ) hr.ne']
  apply Subset.antisymm
  · intro x hx
    obtain ⟨z, -, rfl⟩ := interior_subset hx
    exact ⟨z, he ▸ hx, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    change z ∈ ψ ⁻¹' interior (ψ '' closedBall 0 r)
    rwa [he]

theorem frontier_embedded_closedBall {X : Type*} [TopologicalSpace X] [T2Space X]
    {ψ : ℂ → X} (hψ : IsOpenEmbedding ψ) {r : ℝ} (hr : 0 < r) :
    frontier (ψ '' closedBall 0 r) = ψ '' sphere 0 r := by
  have hc := ((isCompact_closedBall (0 : ℂ) r).image hψ.continuous).isClosed
  rw [frontier, hc.closure_eq, interior_embedded_closedBall hψ hr,
    ← image_sdiff hψ.injective, closedBall_sdiff_ball]

/-- Every disk provided by the enclosure construction is a face for the existing
sphere-tiling machinery. -/
theorem isFace_embedded_ball {X : Type*} [TopologicalSpace X] [T2Space X]
    {ψ : ℂ → X} (hψ : IsOpenEmbedding ψ) {r : ℝ} (hr : 0 < r) :
    IsFace (ψ '' ball 0 r) := by
  refine ⟨hψ.isOpenMap _ isOpen_ball,
    ⟨(nonempty_ball.2 hr).image ψ,
      (convex_ball (0 : ℂ) r).isPreconnected.image ψ hψ.continuous.continuousOn⟩, ?_⟩
  obtain ⟨E, hEb, hEc⟩ :=
    IGBlueprint.Lib.N30_1AffineDiskEmbedding.exists_affine_ball_homeomorph (0 : ℂ) hr
  have hEs : E '' sphere (0 : ℂ) 1 = sphere 0 r := by
    rw [← closedBall_sdiff_ball, image_sdiff E.injective, hEc, hEb, closedBall_sdiff_ball]
  refine ⟨ψ ∘ E ∘ ((↑) : Circle → ℂ),
    hψ.continuous.comp (E.continuous.comp continuous_subtype_val),
    hψ.injective.comp (E.injective.comp Circle.coe_injective), ?_⟩
  rw [frontier_embedded_ball hψ hr, ← hEs]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨E z, ⟨(z : ℂ), z.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩

end CriticalFK.F06

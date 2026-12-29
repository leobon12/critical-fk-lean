import CriticalFK.P215Compact
import CriticalFK.P215Regularity
import CriticalFK.P209Sides

/-! The zeroth half-layer is exactly the base loop, including the plane
chart boundary. Boundedness rules out the coordinate pole. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
namespace CriticalFK.P215
open S10

theorem wall_side_frontier {W : S10.Wall} (hW : W.Valid) (s : Side) :
    frontier (W.side s) = W.loop.trace := by
  obtain ⟨A, B, h⟩ := P209.exists_twoSides hW.1 hW.2
  have key : ∀ {A B}, P209.TwoSides W.loop.trace A B → W.leftPoint ∈ A →
      frontier (W.side s) = W.loop.trace := by
    intro A B h hx
    have hleft : W.left = A := h.compA hx
    have hright : W.right = B := by
      unfold S10.Wall.right
      rw [hleft, ← h.union, union_sdiff_left]
      exact h.disj.symm.sdiff_eq_left
    cases s
    · change frontier W.left = _
      rw [hleft, h.frontierA]
    · change frontier W.right = _
      rw [hright, h.symm.frontierA]
  rcases (h.union ▸ hW.2 : W.leftPoint ∈ A ∪ B) with hx | hx
  · exact key h hx
  · exact key h.symm hx

theorem bounded_image_frontier (U : Window) (hb : Bornology.IsBounded (points U)) :
    pt '' frontier (points U) = frontier (onSphere U) := by
  have hc : pt '' closure (points U) = closure (onSphere U) := by
    apply Subset.antisymm (image_closure_subset_closure_image OnePoint.continuous_coe)
    exact closure_minimal (image_mono subset_closure)
      (hb.isCompact_closure.image OnePoint.continuous_coe).isClosed
  have ho : IsOpen (onSphere U) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen
  change pt '' frontier (U : Set ℂ) = frontier (onSphere U)
  rw [U.isOpen.frontier_eq, image_sdiff (show Function.Injective pt from OnePoint.coe_injective),
    ho.frontier_eq]
  change pt '' closure (points U) \ onSphere U = closure (onSphere U) \ onSphere U
  rw [hc]

theorem bounded_side_chart {W : S10.Wall} {s : Side}
    (hb : Bornology.IsBounded (points (sideWindow W s))) :
    onSphere (sideWindow W s) = W.side s := by
  change pt '' points (sideWindow W s) = W.side s
  rw [points_sideWindow]
  apply Subset.antisymm (image_preimage_subset _ _)
  intro x hx
  obtain ⟨z, _, rfl⟩ := side_closure_subset_chart hb (subset_closure hx)
  exact ⟨z, hx, rfl⟩

theorem drawnHalfLayers_zero_eq_base {J : AuxiliaryField} {W : S10.Wall} {s : Side}
    (hW : W.Valid) (hb : Bornology.IsBounded (points (sideWindow W s))) :
    pt '' drawnHalfLayers (sideWindow W s) (baseMean W s) (baseField J W s) 0 =
      graphBall (graphAt J W s) 0 := by
  rw [drawnHalfLayers_zero, bounded_image_frontier _ hb,
    bounded_side_chart hb, wall_side_frontier hW s, graphBall_zero]
  rfl

theorem L6_9_zero_of (h : CriticalFK.S10.P6_1) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls false J) W → ∀ s : Side,
      IsJordanWindow (sideWindow W s) →
      pt '' drawnHalfLayers (sideWindow W s) (baseMean W s) (baseField J W s) 0 =
        graphBall (graphAt J W s) 0 := by
  filter_upwards [h.2.2.2.1] with J hJ
  intro W hW s hs
  exact drawnHalfLayers_zero_eq_base ((hJ.2.2 false).1 W hW).1 hs.2

end CriticalFK.P215

import CriticalFK.P221RawRoot
import CriticalFK.P221DirichletReaders

/-! Finite-coordinate frontiers of spherical sides. These identities also
apply to the exterior side, whose planar domain is unbounded. -/
noncomputable section
open Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem preimage_frontier_pt (A : Set Sph) :
    pt ⁻¹' frontier A = frontier (pt ⁻¹' A) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage
    OnePoint.continuous_coe A

theorem preimage_closure_pt (A : Set Sph) :
    pt ⁻¹' closure A = closure (pt ⁻¹' A) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage
    OnePoint.continuous_coe A

theorem finite_frontier_onSphere (U : Window) :
    pt ⁻¹' frontier (onSphere U) = frontier (points U) := by
  rw [preimage_frontier_pt]
  congr 1
  exact preimage_image_eq _ OnePoint.coe_injective

theorem finite_frontier_side {W : S10.Wall} (hW : W.Valid) (s : Side) :
    frontier (points (sideWindow W s)) = pt ⁻¹' W.loop.trace := by
  obtain ⟨B, hB⟩ := P205.side_twoSides hW s
  rw [P209.points_sideWindow hW s, ← preimage_frontier_pt, hB.frontierA]

theorem side_trace_eq_planar_frontier {W : S10.Wall} (hW : W.Valid)
    (hp : pole ∉ W.loop.trace) (s : Side) :
    W.loop.trace = pt '' frontier (points (sideWindow W s)) := by
  rw [finite_frontier_side hW s]
  apply Subset.antisymm
  · intro x hx
    have hxp : x ≠ pole := fun h => hp (h ▸ hx)
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hxp
    exact ⟨z, hx, rfl⟩
  · exact image_preimage_subset _ _

theorem finite_side_closure {W : S10.Wall} (hW : W.Valid) (s : Side) :
    pt ⁻¹' closure (W.side s) = closure (points (sideWindow W s)) := by
  rw [preimage_closure_pt, P209.points_sideWindow hW s]

theorem side_closure_without_pole {W : S10.Wall} (hW : W.Valid) (s : Side) :
    closure (W.side s) \ {pole} = pt '' closure (points (sideWindow W s)) := by
  rw [← finite_side_closure hW s]
  ext x
  constructor
  · rintro ⟨hx, hp⟩
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hp
    exact ⟨z, hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, OnePoint.coe_ne_infty z⟩

/-- Confinement concerns wall traces, which avoid the pole. The containing
side itself may contain the pole, so no boundedness premise is needed. -/
theorem root_wall_confinement_all_sides {J : AuxiliaryField} (C : P211.Ctx J)
    {W : S10.Wall} (hW : Occurs (walls false J) W) (s : Side)
    (hp : ∀ i, pole ∉ wallTrace (comparisonWalls J) i) (i : ℕ)
    (hi : (wallTrace (comparisonWalls J) i ∩ onSphere (sideWindow W s)).Nonempty) :
    wallTrace (comparisonWalls J) i ⊆ pt '' closure (points (sideWindow W s)) := by
  obtain ⟨x, hxi, z, hz, rfl⟩ := hi
  cases hV : comparisonWalls J i with
  | none => simp [wallTrace, hV] at hxi
  | some V =>
    have htr : wallTrace (comparisonWalls J) i = V.loop.trace := by simp [wallTrace, hV]
    rw [htr] at hxi ⊢
    have hWv := P202.valid_of (C.val false) hW
    have hzW : pt z ∈ W.side s := by
      rw [P209.points_sideWindow hWv s] at hz
      exact hz
    have hsub : V.loop.trace ⊆ closure (W.side s) := by
      obtain ⟨q, hq⟩ := (occurs_comparisonWalls_iff J V).mp ⟨i, hV⟩
      cases q
      · have hne : V.loop ≠ W.loop := fun h =>
          disjoint_left.mp (P202.side_disj hWv s) hzW (h ▸ hxi)
        exact (P202.sub_side hWv
          (P202.trace_connected (P202.valid_of (C.val false) hq)).isPreconnected
          (P202.disj_of (C.val false) hq hW hne) ⟨pt z, hxi, hzW⟩).trans subset_closure
      · exact noCrossing_into_side hWv (C.nc V W hq hW) ⟨pt z, hxi, hzW⟩
    rw [← side_closure_without_pole hWv s]
    exact fun y hy => ⟨hsub hy, fun he => hp i (he ▸ htr.symm ▸ hy)⟩

end CriticalFK.P221

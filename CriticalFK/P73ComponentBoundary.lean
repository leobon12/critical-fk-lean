import CriticalFK.P73ComponentEdges

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 Equiv SimpleGraph

theorem sameCycle_semiconj_iff {α β : Type} [Finite α] [Finite β]
    (f : Perm α) (g : Perm β) (e : α → β) (hi : Function.Injective e)
    (he : Function.Semiconj e f g) (a b : α) :
    f.SameCycle a b ↔ g.SameCycle (e a) (e b) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have hk' : g^[k] (e a) = e b := by
      rw [← he.iterate_right]
      exact congrArg e hk
    exact hk' ▸ (permGraph_reachable_iff g _ _).mp (permGraph_iterate g (e a) k)
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have hk' : f^[k] a = b := hi ((he.iterate_right k a).trans hk)
    exact hk' ▸ (permGraph_reachable_iff f _ _).mp (permGraph_iterate f a k)

variable {n : ℕ+}

def componentDartInclusion (σ : Rotation n) (A : Finset (Edge n)) (r : Dart n) :
    retainedDarts (componentEdges σ A r) → retainedDarts A :=
  fun a => ⟨a.val, componentEdges_subset σ A r a.property⟩

theorem component_rotation_time (σ : Rotation n) (A : Finset (Edge n)) (r : Dart n)
    (a : retainedDarts (componentEdges σ A r)) :
    returnTime σ (retainedDarts (componentEdges σ A r)) a =
      returnTime σ (retainedDarts A) (componentDartInclusion σ A r a) := by
  have ha := ((mem_componentEdges σ A r a.val).mp a.property).2
  have hm (k : ℕ) : σ^[k] a.val ∈ retainedDarts (componentEdges σ A r) ↔
      σ^[k] a.val ∈ retainedDarts A := by
    change _ ∈ componentEdges σ A r ↔ _ ∈ A
    rw [mem_componentEdges]
    exact and_iff_left (ha.trans (vertex_cluster_reachable σ A
      ((permGraph_reachable_iff σ _ _).mp (permGraph_iterate σ a.val k))))
  apply Nat.le_antisymm
  · exact returnTime_le _ _ _ (returnTime_pos σ (retainedDarts A) _)
      ((hm _).mpr (returnTime_mem σ (retainedDarts A) _))
  · exact returnTime_le _ _ _ (returnTime_pos σ (retainedDarts (componentEdges σ A r)) a)
      ((hm _).mp (returnTime_mem σ (retainedDarts (componentEdges σ A r)) a))

theorem component_rotation_semiconj (σ : Rotation n) (A : Finset (Edge n)) (r : Dart n) :
    Function.Semiconj (componentDartInclusion σ A r)
      (submapRotation σ (componentEdges σ A r)) (submapRotation σ A) := by
  intro a
  apply Subtype.ext
  change σ^[returnTime σ (retainedDarts (componentEdges σ A r)) a] a.val =
    σ^[returnTime σ (retainedDarts A) (componentDartInclusion σ A r a)] a.val
  rw [component_rotation_time]

theorem component_boundary_semiconj (σ : Rotation n) (A : Finset (Edge n)) (r : Dart n) :
    Function.Semiconj (componentDartInclusion σ A r)
      (submapBoundary σ (componentEdges σ A r)) (submapBoundary σ A) := by
  have hi := (component_rotation_semiconj σ A r).inverses_right
    (submapRotation σ (componentEdges σ A r)).right_inv (submapRotation σ A).left_inv
  intro a
  exact hi (submapFlip (componentEdges σ A r) a)

theorem submap_boundary_return_forward (σ : Rotation n) (A : Finset (Edge n)) :
    submapBoundary σ A = returnPerm (boundaryPerm σ A)⁻¹ (retainedDarts A) := by
  rw [returnPerm_inv, ← submap_boundary_return, inv_inv]

theorem component_boundary_sameCycle (σ : Rotation n) (A : Finset (Edge n)) (r : Dart n)
    (a b : retainedDarts (componentEdges σ A r)) :
    (submapBoundary σ (componentEdges σ A r)).SameCycle a b ↔
      ((boundaryPerm σ A)⁻¹).SameCycle a.val b.val := by
  rw [sameCycle_semiconj_iff _ _ (componentDartInclusion σ A r)
    (fun _ _ h => Subtype.ext (congrArg (fun z : retainedDarts A => z.val) h))
    (component_boundary_semiconj σ A r)]
  rw [submap_boundary_return_forward, returnPerm_sameCycle]
  rfl

#print axioms component_boundary_sameCycle
end CriticalFK.P73

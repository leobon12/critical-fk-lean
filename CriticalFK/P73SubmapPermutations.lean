import CriticalFK.P73ReturnOperations

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 Equiv SimpleGraph

variable {α : Type} [Finite α]

def keptRepresentative (f : Perm α) (S : Set α) (fallback : S) (x : α) : S :=
  if h : ∃ a : S, f.SameCycle x a.val then h.choose else fallback

theorem keptRepresentative_spec (f : Perm α) (S : Set α) (fallback : S) (x : α)
    (hx : ∃ a : S, f.SameCycle x a.val) :
    f.SameCycle x (keptRepresentative f S fallback x).val := by
  simp only [keptRepresentative, dif_pos hx]
  exact hx.choose_spec

theorem keptRepresentative_cycle (f : Perm α) (S : Set α) (fallback : S) {x y : α}
    (hxy : f.SameCycle x y) :
    (returnPerm f S).SameCycle (keptRepresentative f S fallback x)
      (keptRepresentative f S fallback y) := by
  by_cases hx : ∃ a : S, f.SameCycle x a.val
  · have hy : ∃ a : S, f.SameCycle y a.val := ⟨hx.choose, hxy.symm.trans hx.choose_spec⟩
    apply (returnPerm_sameCycle f S _ _).mpr
    exact (keptRepresentative_spec f S fallback x hx).symm.trans
      (hxy.trans (keptRepresentative_spec f S fallback y hy))
  · have hy : ¬ ∃ a : S, f.SameCycle y a.val :=
      fun ⟨a, ha⟩ => hx ⟨a, hxy.trans ha⟩
    simp only [keptRepresentative, dif_neg hx, dif_neg hy]
    exact .rfl

theorem keptRepresentative_mem (f : Perm α) (S : Set α) (fallback : S) (x : S) :
    (returnPerm f S).SameCycle (keptRepresentative f S fallback x.val) x := by
  apply (returnPerm_sameCycle f S _ _).mpr
  exact (keptRepresentative_spec f S fallback x.val ⟨x, .rfl⟩).symm

variable {n : ℕ+}

def retainedDarts (A : Finset (Edge n)) : Set (Dart n) := {a | a.1 ∈ A}

theorem flip_retained (A : Finset (Edge n)) (a : Dart n) :
    edgeFlip n a ∈ retainedDarts A ↔ a ∈ retainedDarts A := by
  simp [retainedDarts, P70.edgeFlip_apply]

def submapFlip (A : Finset (Edge n)) : Perm (retainedDarts A) :=
  (edgeFlip n).subtypePerm (flip_retained A)

def submapRotation (σ : Rotation n) (A : Finset (Edge n)) : Perm (retainedDarts A) :=
  returnPerm σ (retainedDarts A)

def submapBoundary (σ : Rotation n) (A : Finset (Edge n)) : Perm (retainedDarts A) :=
  (submapRotation σ A)⁻¹ * submapFlip A

def submapGraph (σ : Rotation n) (A : Finset (Edge n)) : SimpleGraph (retainedDarts A) :=
  relationGraph (fun a b => submapRotation σ A a = b ∨ submapFlip A a = b)

theorem submapFlip_apply (A : Finset (Edge n)) (a : retainedDarts A) :
    (submapFlip A a).val = edgeFlip n a.val := rfl

theorem submapFlip_inv (A : Finset (Edge n)) : (submapFlip A)⁻¹ = submapFlip A := by
  apply Equiv.ext
  intro a
  apply (submapFlip A).injective
  rw [Perm.inv_def, Equiv.apply_symm_apply]
  apply Subtype.ext
  exact (edgeFlip_involutive' a.val).symm

theorem submap_cycle_reachable (σ : Rotation n) (A : Finset (Edge n))
    {a b : retainedDarts A} (h : (submapRotation σ A).SameCycle a b) :
    (submapGraph σ A).Reachable a b := by
  apply graph_transfer (permGraph (submapRotation σ A)) _ _
    ((permGraph_reachable_iff _ _ _).mpr h)
  intro x y hxy
  exact Adj.reachable ⟨hxy.1, hxy.2.elim (fun h => Or.inl (Or.inl h))
    (fun h => Or.inr (Or.inl h))⟩

theorem submap_flip_reachable (σ : Rotation n) (A : Finset (Edge n))
    (a : retainedDarts A) : (submapGraph σ A).Reachable a (submapFlip A a) := by
  apply Adj.reachable
  refine ⟨?_, Or.inl (Or.inr rfl)⟩
  intro h
  exact edgeFlip_ne' a.val (congrArg Subtype.val h).symm

theorem vertex_cluster_reachable (σ : Rotation n) (A : Finset (Edge n))
    {a b : Dart n} (h : σ.SameCycle a b) : (clusterGraph σ A).Reachable a b := by
  apply graph_transfer (permGraph σ) _ _ ((permGraph_reachable_iff _ _ _).mpr h)
  intro x y hxy
  rcases hxy.2 with hxy | hxy
  · subst y; exact cluster_rotate σ A x
  · subst x; exact (cluster_rotate σ A y).symm

theorem submap_reachable_forward (σ : Rotation n) (A : Finset (Edge n))
    {a b : retainedDarts A} (h : (submapGraph σ A).Reachable a b) :
    (clusterGraph σ A).Reachable a.val b.val := by
  apply graph_reachable_map_on (submapGraph σ A) _ Subtype.val (fun _ => True)
    (fun _ _ _ _ => trivial) _ h trivial
  intro x y hxy _
  rcases hxy.2 with (hr | he) | (hr | he)
  · subst y
    exact vertex_cluster_reachable σ A (returnPerm_cycle_step σ _ x)
  · subst y
    exact cluster_flip σ A x.val x.property
  · subst x
    exact (vertex_cluster_reachable σ A (returnPerm_cycle_step σ _ y)).symm
  · subst x
    exact (cluster_flip σ A y.val y.property).symm

theorem submap_reachable_iff (σ : Rotation n) (A : Finset (Edge n))
    (a b : retainedDarts A) : (submapGraph σ A).Reachable a b ↔
      (clusterGraph σ A).Reachable a.val b.val := by
  refine ⟨submap_reachable_forward σ A, ?_⟩
  let v : Dart n → (submapGraph σ A).ConnectedComponent := fun x =>
    (submapGraph σ A).connectedComponentMk (keptRepresentative σ (retainedDarts A) a x)
  have hv : ∀ x : retainedDarts A, v x.val = (submapGraph σ A).connectedComponentMk x := by
    intro x
    exact ConnectedComponent.eq.mpr (submap_cycle_reachable σ A
      (keptRepresentative_mem σ _ a x))
  have hr : ∀ x, v (σ x) = v x := by
    intro x
    exact ConnectedComponent.eq.mpr (submap_cycle_reachable σ A
      (keptRepresentative_cycle σ _ a (Perm.SameCycle.apply_left .rfl)))
  have he : ∀ x : Dart n, x.1 ∈ A → v x = v (edgeFlip n x) := by
    intro x hx
    exact (hv ⟨x, hx⟩).trans
      ((ConnectedComponent.eq.mpr (submap_flip_reachable σ A ⟨x, hx⟩)).trans
        (hv (submapFlip A ⟨x, hx⟩)).symm)
  intro hab
  have hlabel : v a.val = v b.val := graph_invariant (clusterGraph σ A) v (by
    intro x y hxy
    rcases hxy.2 with (hxy | ⟨hm, hxy⟩) | (hxy | ⟨hm, hxy⟩)
    · subst y; exact (hr x).symm
    · subst y; exact he x hm
    · subst x; exact hr y
    · subst x; exact (he y hm).symm) hab
  rw [hv a, hv b] at hlabel
  exact ConnectedComponent.eq.mp hlabel

theorem submap_boundary_return (σ : Rotation n) (A : Finset (Edge n)) :
    (submapBoundary σ A)⁻¹ = returnPerm (boundaryPerm σ A) (retainedDarts A) := by
  have hg : ∀ a : Dart n, partialFlip A a ∈ retainedDarts A ↔ a ∈ retainedDarts A := by
    intro a
    by_cases ha : a.1 ∈ A <;> simp [partialFlip_apply, retainedDarts, ha, P70.edgeFlip_apply]
  have hfix : ∀ a : Dart n, a ∉ retainedDarts A → partialFlip A a = a := by
    intro a ha
    exact if_neg ha
  have he : (partialFlip A).subtypePerm hg = submapFlip A := by
    apply Equiv.ext
    intro a
    apply Subtype.ext
    exact if_pos a.property
  rw [boundaryPerm, returnPerm_mul_left σ (partialFlip A) _ hg hfix, he]
  rw [submapBoundary, mul_inv_rev, inv_inv, submapFlip_inv]
  rfl

#print axioms submap_reachable_iff
#print axioms submap_boundary_return
end CriticalFK.P73

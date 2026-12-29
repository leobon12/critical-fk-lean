import CriticalFK.P73GraphJoin
import CriticalFK.P70Flags

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 Equiv SimpleGraph

variable {n : ℕ+}

def partialFlip (A : Finset (Edge n)) : Rotation n :=
  (show Function.Involutive (fun d : Dart n => if d.1 ∈ A then edgeFlip n d else d) from by
    intro d
    by_cases h : d.1 ∈ A <;> simp [h, P70.edgeFlip_apply]).toPerm

theorem partialFlip_apply (A : Finset (Edge n)) (d : Dart n) :
    partialFlip A d = if d.1 ∈ A then edgeFlip n d else d := rfl

theorem partialFlip_empty : partialFlip (∅ : Finset (Edge n)) = 1 := by
  apply Equiv.ext
  intro d
  simp [partialFlip_apply]

theorem partialFlip_univ : partialFlip (Finset.univ : Finset (Edge n)) = edgeFlip n := by
  apply Equiv.ext
  intro d
  simp [partialFlip_apply]

theorem partialFlip_insert (A : Finset (Edge n)) (i : Edge n) (hi : i ∉ A) :
    partialFlip (insert i A) = (@Equiv.swap (Dart n) (Classical.decEq _) (i, false) (i, true)) * partialFlip A := by
  apply Equiv.ext
  intro d
  rcases d with ⟨j, b⟩
  by_cases hj : j = i
  · subst j
    cases b <;> simp [partialFlip_apply, hi, P70.edgeFlip_apply]
  · have hj' : i ≠ j := Ne.symm hj
    cases b <;> by_cases ha : j ∈ A <;>
      simp [partialFlip_apply, ha, hj, hj', P70.edgeFlip_apply,
        Perm.mul_apply, swap_apply_def]

/-- Boundary permutation of the spanning ribbon subgraph; deleted darts remain
as vertex markers, so isolated vertices retain one cycle. -/
def boundaryPerm (σ : Rotation n) (A : Finset (Edge n)) : Rotation n := partialFlip A * σ

theorem boundaryPerm_insert (σ : Rotation n) (A : Finset (Edge n)) (i : Edge n)
    (hi : i ∉ A) :
    boundaryPerm σ (insert i A) = (@Equiv.swap (Dart n) (Classical.decEq _) (i, false) (i, true)) * boundaryPerm σ A := by
  simp only [boundaryPerm, partialFlip_insert A i hi, mul_assoc]

theorem edgeFlip_involutive' (d : Dart n) : edgeFlip n (edgeFlip n d) = d := by
  simp [P70.edgeFlip_apply]

theorem edgeFlip_ne' (d : Dart n) : edgeFlip n d ≠ d := by
  rcases d with ⟨i, b⟩
  cases b <;> simp [P70.edgeFlip_apply]

theorem cluster_rotate (σ : Rotation n) (A : Finset (Edge n)) (d : Dart n) :
    (clusterGraph σ A).Reachable d (σ d) := by
  by_cases h : d = σ d
  · rw [← h]
  · exact Adj.reachable ⟨h, Or.inl (Or.inl rfl)⟩

theorem cluster_flip (σ : Rotation n) (A : Finset (Edge n)) (d : Dart n)
    (hd : d.1 ∈ A) : (clusterGraph σ A).Reachable d (edgeFlip n d) :=
  Adj.reachable ⟨(edgeFlip_ne' d).symm, Or.inl (Or.inr ⟨hd, rfl⟩)⟩

theorem boundaryPerm_reachable (σ : Rotation n) (A : Finset (Edge n)) (d : Dart n) :
    (clusterGraph σ A).Reachable d (boundaryPerm σ A d) := by
  have h := cluster_rotate σ A d
  change (clusterGraph σ A).Reachable d (partialFlip A (σ d))
  rw [partialFlip_apply]
  split_ifs with hd
  · exact h.trans (cluster_flip σ A (σ d) hd)
  · exact h

theorem boundary_cycle_reachable (σ : Rotation n) (A : Finset (Edge n))
    {a b : Dart n} (h : (boundaryPerm σ A).SameCycle a b) :
    (clusterGraph σ A).Reachable a b := by
  apply graph_transfer (permGraph (boundaryPerm σ A)) (clusterGraph σ A) _
    ((permGraph_reachable_iff _ _ _).mpr h)
  intro x y h
  rcases h.2 with h | h
  · subst y; exact boundaryPerm_reachable σ A x
  · subst x; exact (boundaryPerm_reachable σ A y).symm

theorem edge_occurrences (i : Edge n) (a b : Dart n) :
    (a.1 = i ∧ edgeFlip n a = b) ↔
      (a = (i, false) ∧ b = (i, true)) ∨ (a = (i, true) ∧ b = (i, false)) := by
  rcases a with ⟨j, c⟩
  rcases b with ⟨k, d⟩
  cases c <;> cases d <;> simp [P70.edgeFlip_apply, Prod.mk.injEq] <;> aesop

theorem clusterGraph_insert (σ : Rotation n) (A : Finset (Edge n)) (i : Edge n) :
    clusterGraph σ (insert i A) = clusterGraph σ A ⊔ edge (i, false) (i, true) := by
  ext a b
  simp only [clusterGraph, relationGraph, sup_adj, edge_adj, Finset.mem_insert,
    or_and_right, edge_occurrences]
  tauto

theorem clusterGraph_empty (σ : Rotation n) : clusterGraph σ ∅ = vertexGraph σ := by
  ext a b
  simp [clusterGraph, vertexGraph, relationGraph]

theorem cycleCount_boundary_empty (σ : Rotation n) :
    cycleCount (boundaryPerm σ ∅) = vertexCount σ := by
  rw [boundaryPerm, partialFlip_empty, one_mul]
  change Nat.card (Vertex σ) = vertexCount σ
  unfold vertexCount
  rw [Nat.card_eq_fintype_card]

theorem cycleCount_boundary_univ (σ : Rotation n) :
    cycleCount (boundaryPerm σ Finset.univ) = vertexCount (faceRotation σ) := by
  have he : boundaryPerm σ Finset.univ = (faceRotation σ)⁻¹ := by
    apply Equiv.ext
    intro d
    simp [boundaryPerm, partialFlip_univ, faceRotation, Perm.mul_apply, edgeFlip,
      Perm.inv_def]
  rw [he]
  change Nat.card (permGraph (faceRotation σ)⁻¹).ConnectedComponent = _
  have h : (permGraph (faceRotation σ)⁻¹).ConnectedComponent ≃
      (vertexGraph (faceRotation σ)).ConnectedComponent :=
    componentEquiv _ _ (fun a b => by
      rw [permGraph_reachable_iff]
      change _ ↔ (permGraph (faceRotation σ)).Reachable a b
      rw [permGraph_reachable_iff, Perm.sameCycle_inv])
  rw [Nat.card_congr h]
  exact @Nat.card_eq_fintype_card _ _

#print axioms cycleCount_boundary_univ
#print axioms clusterGraph_insert
end CriticalFK.P73

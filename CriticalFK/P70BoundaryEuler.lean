import CriticalFK.P70BoundaryPermutations
import Mathlib.Data.Finset.Interval

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

theorem k_eq_natcard {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) :
    k σ A = Nat.card (clusterGraph σ A).ConnectedComponent := (Nat.card_eq_fintype_card).symm

def eulerDefect {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) : ℤ :=
  2 * (k σ A : ℤ) - vertexCount σ + A.card - boundaryCount σ A

theorem eulerDefect_insert {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n))
    (e : Edge n) (he : e ∉ A) : eulerDefect σ A ≤ eulerDefect σ (insert e A) := by
  have hcard := Finset.card_insert_of_notMem he
  have hb := boundaryCount_insert_bounds σ A e he
  by_cases hc : (clusterGraph σ A).connectedComponentMk (e, false) =
      (clusterGraph σ A).connectedComponentMk (e, true)
  · have hk : k σ (insert e A) = k σ A := by
      rw [k_eq_natcard, k_eq_natcard, cluster_insert_graph]
      exact joinEdge_card_same _ _ _ hc
    unfold eulerDefect
    omega
  · have hk : k σ (insert e A) + 1 = k σ A := by
      rw [k_eq_natcard, k_eq_natcard, cluster_insert_graph]
      exact joinEdge_card_different _ _ _ hc
    have hm := boundaryCount_insert_merge σ A e he hc
    unfold eulerDefect
    omega

theorem eulerDefect_monotone {n : ℕ+} (σ : Rotation n) : Monotone (eulerDefect σ) :=
  Finset.monotone_iff_forall_le_insert.mpr (fun A _ he => eulerDefect_insert σ A _ he)

theorem partialFlipPerm_empty {n : ℕ+} : partialFlipPerm (∅ : Finset (Edge n)) = 1 := by
  apply Equiv.ext; intro d; simp [partialFlipPerm, partialFlip]

theorem partialFlipPerm_univ {n : ℕ+} : partialFlipPerm (Finset.univ : Finset (Edge n)) = edgeFlip n := by
  apply Equiv.ext; intro d; simp [partialFlipPerm, partialFlip]

theorem clusterGraph_empty {n : ℕ+} (σ : Rotation n) : clusterGraph σ ∅ = vertexGraph σ := by
  ext x y; simp [clusterGraph, vertexGraph, relationGraph]

theorem eulerDefect_empty {n : ℕ+} (σ : Rotation n) : eulerDefect σ ∅ = 0 := by
  have hk : k σ ∅ = vertexCount σ := by
    rw [k_eq_natcard, clusterGraph_empty, Nat.card_eq_fintype_card]; rfl
  have hb : boundaryCount σ ∅ = vertexCount σ := by
    unfold boundaryCount boundaryPerm
    rw [partialFlipPerm_empty, one_mul]
    change Nat.card (Vertex σ) = Fintype.card (Vertex σ)
    exact Nat.card_eq_fintype_card
  simp only [eulerDefect, hk, hb, Finset.card_empty, Nat.cast_zero]
  ring

theorem permGraph_symm {α : Type} (p : Equiv.Perm α) : permGraph p.symm = permGraph p := by
  ext x y
  simp only [permGraph, relationGraph, Equiv.symm_apply_eq]
  tauto

theorem boundaryPerm_univ {n : ℕ+} (σ : Rotation n) :
    boundaryPerm σ Finset.univ = (faceRotation σ).symm := by
  rw [boundaryPerm, partialFlipPerm_univ]
  apply Equiv.ext
  intro d
  apply (faceRotation σ).injective
  simp only [Equiv.apply_symm_apply]
  change σ.symm (edgeFlip n (edgeFlip n (σ d))) = d
  rw [show edgeFlip n (edgeFlip n (σ d)) = σ d from by
    simp only [edgeFlip_apply, Bool.not_not]]
  exact σ.symm_apply_apply d

theorem k_univ {n : ℕ+} (M : PlanarMap n) : k M.val Finset.univ = 1 := by
  letI : Subsingleton (clusterGraph M.val Finset.univ).ConnectedComponent :=
    SimpleGraph.Preconnected.subsingleton_connectedComponent M.property.1
  letI : Nonempty (clusterGraph M.val Finset.univ).ConnectedComponent :=
    ⟨(clusterGraph M.val Finset.univ).connectedComponentMk (root n)⟩
  letI : Unique (clusterGraph M.val Finset.univ).ConnectedComponent :=
    { default := (clusterGraph M.val Finset.univ).connectedComponentMk (root n)
      uniq := fun _ => Subsingleton.elim _ _ }
  exact Fintype.card_unique

theorem eulerDefect_univ {n : ℕ+} (M : PlanarMap n) : eulerDefect M.val Finset.univ = 0 := by
  have hb : boundaryCount M.val Finset.univ = vertexCount (faceRotation M.val) := by
    unfold boundaryCount
    rw [boundaryPerm_univ, permGraph_symm]
    change Nat.card (Vertex (faceRotation M.val)) = Fintype.card (Vertex (faceRotation M.val))
    exact Nat.card_eq_fintype_card
  have he := M.property.2
  have hc : (Finset.univ : Finset (Edge n)).card = (n : ℕ) := Fintype.card_fin _
  simp only [eulerDefect, k_univ, Nat.cast_one, hb, hc]
  omega

theorem eulerDefect_zero {n : ℕ+} (M : PlanarMap n) (A : Finset (Edge n)) : eulerDefect M.val A = 0 := by
  have h0 := eulerDefect_monotone M.val (Finset.empty_subset A)
  have h1 := eulerDefect_monotone M.val (Finset.subset_univ A)
  rw [eulerDefect_empty] at h0
  rw [eulerDefect_univ] at h1
  omega

theorem boundary_euler {n : ℕ+} (M : PlanarMap n) (A : Finset (Edge n)) :
    (boundaryCount M.val A : ℤ) = 2 * (k M.val A : ℤ) + A.card - vertexCount M.val := by
  have he := eulerDefect_zero M A
  unfold eulerDefect at he
  omega

#print axioms boundary_euler
end CriticalFK.P70

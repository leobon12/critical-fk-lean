import CriticalFK.P73PartialFlip
import Mathlib.Data.Finset.Interval

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 Equiv SimpleGraph

variable {n : ℕ+}

theorem k_eq_nat_card (σ : Rotation n) (A : Finset (Edge n)) :
    k σ A = Nat.card (clusterGraph σ A).ConnectedComponent :=
  (@Nat.card_eq_fintype_card _ _).symm

theorem k_insert_connected (σ : Rotation n) (A : Finset (Edge n)) (i : Edge n)
    (h : (clusterGraph σ A).Reachable (i, false) (i, true)) :
    k σ (insert i A) = k σ A := by
  rw [k_eq_nat_card, k_eq_nat_card, clusterGraph_insert]
  exact componentCount_join_of_reachable _ _ _ h

theorem k_insert_disconnected (σ : Rotation n) (A : Finset (Edge n)) (i : Edge n)
    (h : ¬ (clusterGraph σ A).Reachable (i, false) (i, true)) :
    k σ (insert i A) + 1 = k σ A := by
  rw [k_eq_nat_card, k_eq_nat_card, clusterGraph_insert]
  exact componentCount_join_of_not_reachable _ _ _ h

/-- Twice the genus of a possibly disconnected spanning ribbon subgraph. -/
def ribbonDefect (σ : Rotation n) (A : Finset (Edge n)) : ℤ :=
  2 * (k σ A : ℤ) - vertexCount σ + A.card - cycleCount (boundaryPerm σ A)

theorem ribbonDefect_empty (σ : Rotation n) : ribbonDefect σ ∅ = 0 := by
  have hk : k σ ∅ = vertexCount σ := by simp [k, clusterGraph_empty, vertexCount]
  simp only [ribbonDefect, hk, cycleCount_boundary_empty, Finset.card_empty, Nat.cast_zero]
  ring

theorem ribbonDefect_insert_le (σ : Rotation n) (A : Finset (Edge n)) (i : Edge n)
    (hi : i ∉ A) : ribbonDefect σ A ≤ ribbonDefect σ (insert i A) := by
  have hn : (i, false) ≠ (i, true) := by simp
  have hcard := Finset.card_insert_of_notMem hi
  by_cases h : (clusterGraph σ A).Reachable (i, false) (i, true)
  · have hk := k_insert_connected σ A i h
    by_cases hc : (boundaryPerm σ A).SameCycle (i, false) (i, true)
    · have hb := cycleCount_swap_split (boundaryPerm σ A) _ _ hn hc
      rw [← boundaryPerm_insert σ A i hi] at hb
      unfold ribbonDefect
      omega
    · have hb := cycleCount_swap_join (boundaryPerm σ A) _ _ hc
      rw [← boundaryPerm_insert σ A i hi] at hb
      unfold ribbonDefect
      omega
  · have hk := k_insert_disconnected σ A i h
    have hc : ¬ (boundaryPerm σ A).SameCycle (i, false) (i, true) :=
      fun hc => h (boundary_cycle_reachable σ A hc)
    have hb := cycleCount_swap_join (boundaryPerm σ A) _ _ hc
    rw [← boundaryPerm_insert σ A i hi] at hb
    unfold ribbonDefect
    omega

theorem ribbonDefect_mono (σ : Rotation n) : Monotone (ribbonDefect σ) :=
  Finset.monotone_iff_forall_le_insert.mpr (fun A i hi => ribbonDefect_insert_le σ A i hi)

theorem k_univ_of_connected (σ : Rotation n)
    (h : ∀ a b, (clusterGraph σ Finset.univ).Reachable a b) :
    k σ Finset.univ = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨(clusterGraph σ Finset.univ).connectedComponentMk (root n), ?_⟩
  intro c
  refine c.ind ?_
  intro a
  exact ConnectedComponent.eq.mpr (h a (root n))

theorem ribbonDefect_univ (M : PlanarMap n) : ribbonDefect M.val Finset.univ = 0 := by
  have hk := k_univ_of_connected M.val M.property.1
  have he := M.property.2
  unfold ribbonDefect
  rw [hk, cycleCount_boundary_univ, Finset.card_univ, Fintype.card_fin]
  omega

theorem ribbonDefect_planar (M : PlanarMap n) (A : Finset (Edge n)) :
    ribbonDefect M.val A = 0 := by
  have h0 := ribbonDefect_mono M.val (Finset.empty_subset A)
  have h1 := ribbonDefect_mono M.val (Finset.subset_univ A)
  rw [ribbonDefect_empty] at h0
  rw [ribbonDefect_univ] at h1
  exact le_antisymm h1 h0

theorem ribbonEuler (M : PlanarMap n) (A : Finset (Edge n)) :
    cycleCount (boundaryPerm M.val A) + vertexCount M.val = 2 * k M.val A + A.card := by
  have h := ribbonDefect_planar M A
  unfold ribbonDefect at h
  omega

/-- An omitted edge joins two occurrences of the same boundary precisely when
its endpoints already lie in the same component of a planar subgraph. -/
theorem omitted_edge_boundary_iff (M : PlanarMap n) (A : Finset (Edge n)) (i : Edge n)
    (hi : i ∉ A) :
    (boundaryPerm M.val A).SameCycle (i, false) (i, true) ↔
      (clusterGraph M.val A).Reachable (i, false) (i, true) := by
  constructor
  · exact boundary_cycle_reachable M.val A
  · intro h
    by_contra hc
    have hk := k_insert_connected M.val A i h
    have hb := cycleCount_swap_join (boundaryPerm M.val A) _ _ hc
    rw [← boundaryPerm_insert M.val A i hi] at hb
    have h0 := ribbonEuler M A
    have h1 := ribbonEuler M (insert i A)
    have ha := Finset.card_insert_of_notMem hi
    omega

#print axioms ribbonEuler
#print axioms omitted_edge_boundary_iff
end CriticalFK.P73

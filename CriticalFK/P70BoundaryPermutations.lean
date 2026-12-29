import CriticalFK.P70PermutationSurgery

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

def partialFlip {n : ℕ+} (A : Finset (Edge n)) (d : Dart n) : Dart n :=
  if d.1 ∈ A then edgeFlip n d else d

theorem partialFlip_involutive {n : ℕ+} (A : Finset (Edge n)) : Function.Involutive (partialFlip A) := by
  intro d
  by_cases hd : d.1 ∈ A <;> simp [partialFlip, hd, edgeFlip_apply]

def partialFlipPerm {n : ℕ+} (A : Finset (Edge n)) : Rotation n :=
  (partialFlip_involutive A).toPerm

def boundaryPerm {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) : Rotation n :=
  partialFlipPerm A * σ

def boundaryCount {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) : ℕ :=
  Nat.card (permGraph (boundaryPerm σ A)).ConnectedComponent

theorem partialFlip_insert {n : ℕ+} (A : Finset (Edge n)) (e : Edge n) (he : e ∉ A) :
    partialFlipPerm (insert e A) = @Equiv.swap (Dart n) (Classical.decEq _) (e, false) (e, true) * partialFlipPerm A := by
  apply Equiv.ext
  intro d
  rcases d with ⟨f, b⟩
  change partialFlip (insert e A) (f, b) = @Equiv.swap (Dart n) (Classical.decEq _) (e, false) (e, true) (partialFlip A (f, b))
  by_cases hf : f = e
  · subst f; cases b <;> simp [partialFlip, he, edgeFlip_apply]
  · cases b <;> by_cases ha : f ∈ A <;>
      simp [partialFlip, hf, Ne.symm hf, ha, edgeFlip_apply, Equiv.swap_apply_def]

theorem boundaryPerm_insert {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n))
    (e : Edge n) (he : e ∉ A) :
    boundaryPerm σ (insert e A) = @Equiv.swap (Dart n) (Classical.decEq _) (e, false) (e, true) * boundaryPerm σ A := by
  rw [boundaryPerm, partialFlip_insert A e he, mul_assoc]; rfl

theorem cluster_insert_graph {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (e : Edge n) :
    clusterGraph σ (insert e A) = joinEdge (clusterGraph σ A) (e, false) (e, true) := by
  ext x y
  rcases x with ⟨f, b⟩
  rcases y with ⟨g, c⟩
  cases b <;> cases c <;>
    simp only [clusterGraph, joinEdge, relationGraph, Finset.mem_insert, edgeFlip_apply,
      Bool.not_false, Bool.not_true, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
      and_true, and_false, true_and, false_and, or_false, false_or, ne_eq]
  all_goals aesop

theorem cluster_partialFlip {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (d : Dart n) :
    (clusterGraph σ A).Reachable d (partialFlip A d) := by
  by_cases hd : d.1 ∈ A
  · rw [partialFlip, ite_eq_left hd]
    apply SimpleGraph.Adj.reachable
    refine ⟨?_, Or.inl (Or.inr ⟨hd, rfl⟩)⟩
    intro he
    have hb := congrArg Prod.snd he
    rw [edgeFlip_apply] at hb
    cases hbit : d.2 <;> simp only [Prod.snd, hbit, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false] at hb
  · rw [partialFlip, ite_eq_right hd]

theorem cluster_rotation {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (d : Dart n) :
    (clusterGraph σ A).Reachable d (σ d) := by
  by_cases hd : d = σ d
  · rw [← hd]
  · exact SimpleGraph.Adj.reachable ⟨hd, Or.inl (Or.inl rfl)⟩

theorem boundary_cluster {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) {d e : Dart n}
    (h : (permGraph (boundaryPerm σ A)).Reachable d e) : (clusterGraph σ A).Reachable d e := by
  have hs : ∀ d, (clusterGraph σ A).Reachable d (boundaryPerm σ A d) := fun d =>
    (cluster_rotation σ A d).trans (cluster_partialFlip σ A (σ d))
  apply reachable_map (permGraph (boundaryPerm σ A)) (clusterGraph σ A) id _ h
  intro a b hab
  rcases hab.2 with hab | hab
  · subst b; exact hs a
  · subst a; exact (hs b).symm

theorem boundaryCount_insert_bounds {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n))
    (e : Edge n) (he : e ∉ A) :
    boundaryCount σ A ≤ boundaryCount σ (insert e A) + 1 ∧
      boundaryCount σ (insert e A) ≤ boundaryCount σ A + 1 := by
  classical
  have h := swap_cycle_bounds (boundaryPerm σ A) (e, false) (e, true)
  simpa only [boundaryCount, boundaryPerm_insert σ A e he] using h

theorem boundaryCount_insert_merge {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n))
    (e : Edge n) (he : e ∉ A)
    (hdis : (clusterGraph σ A).connectedComponentMk (e, false) ≠
      (clusterGraph σ A).connectedComponentMk (e, true)) :
    boundaryCount σ (insert e A) + 1 = boundaryCount σ A := by
  classical
  have hd : (permGraph (boundaryPerm σ A)).connectedComponentMk (e, false) ≠
      (permGraph (boundaryPerm σ A)).connectedComponentMk (e, true) := by
    intro hc
    exact hdis (SimpleGraph.ConnectedComponent.eq.mpr
      (boundary_cluster σ A (SimpleGraph.ConnectedComponent.eq.mp hc)))
  have h := swap_cycle_merge (boundaryPerm σ A) (e, false) (e, true) hd
  simpa only [boundaryCount, boundaryPerm_insert σ A e he] using h

#print axioms boundaryCount_insert_merge
end CriticalFK.P70

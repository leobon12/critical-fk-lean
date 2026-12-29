import CriticalFK.P70BoundaryEuler
import CriticalFK.P70Perimeters

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

def flagBoundary {n : ℕ+} (σ : Rotation n) (t : ST1.Flag n) : Dart n :=
  if t.2 then σ.symm t.1 else t.1

theorem flagBoundary_link {n : ℕ+} (σ : Rotation n) (t : ST1.Flag n) :
    flagBoundary σ (across σ 1 t) = flagBoundary σ t := by
  rcases t with ⟨d, b⟩
  cases b <;> simp [flagBoundary, across_one]

theorem seam_partialFlip {n : ℕ+} (M : Decorated n) (t : ST1.Flag n) :
    seam M t = (partialFlip M.2 t.1, !t.2) := by
  unfold seam partialFlip
  split <;> simp only [across_zero, across_two]

theorem boundaryPerm_symm_apply {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (d : Dart n) :
    (boundaryPerm σ A).symm d = σ.symm (partialFlip A d) := rfl

theorem flagBoundary_seam {n : ℕ+} (M : Decorated n) (t : ST1.Flag n) :
    (permGraph (boundaryPerm M.1.val M.2)).connectedComponentMk (flagBoundary M.1.val (seam M t)) =
      (permGraph (boundaryPerm M.1.val M.2)).connectedComponentMk (flagBoundary M.1.val t) := by
  rcases t with ⟨d, b⟩
  rw [seam_partialFlip]
  cases b
  · change (permGraph (boundaryPerm M.1.val M.2)).connectedComponentMk
      (M.1.val.symm (partialFlip M.2 d)) = (permGraph (boundaryPerm M.1.val M.2)).connectedComponentMk d
    exact vertex_step_symm (boundaryPerm M.1.val M.2) d
  · change (permGraph (boundaryPerm M.1.val M.2)).connectedComponentMk (partialFlip M.2 d) =
      (permGraph (boundaryPerm M.1.val M.2)).connectedComponentMk (M.1.val.symm d)
    have he := component_perm_step (boundaryPerm M.1.val M.2) (M.1.val.symm d)
    have hh : boundaryPerm M.1.val M.2 (M.1.val.symm d) = partialFlip M.2 d := by
      change partialFlip M.2 (M.1.val (M.1.val.symm d)) = _
      rw [Equiv.apply_symm_apply]
    rw [hh] at he
    exact he

theorem flagBoundary_anchor {n : ℕ+} (M : Decorated n) (t : ST1.Flag n) :
    (interfaceGraph M.1.val M.2).connectedComponentMk t =
      (interfaceGraph M.1.val M.2).connectedComponentMk (flagBoundary M.1.val t, false) := by
  rcases t with ⟨d, b⟩
  cases b
  · rfl
  · exact (link_component M (d, true)).symm

theorem boundary_flag_step {n : ℕ+} (M : Decorated n) (d : Dart n) :
    (interfaceGraph M.1.val M.2).connectedComponentMk (boundaryPerm M.1.val M.2 d, false) =
      (interfaceGraph M.1.val M.2).connectedComponentMk (d, false) := by
  have hs := seam_component M (M.1.val d, true)
  rw [seam_partialFlip] at hs
  exact hs.trans (link_component M (d, false))

theorem boundary_interfaces_iff {n : ℕ+} (M : Decorated n) (t u : ST1.Flag n) :
    (interfaceGraph M.1.val M.2).Reachable t u ↔
      (permGraph (boundaryPerm M.1.val M.2)).connectedComponentMk (flagBoundary M.1.val t) =
      (permGraph (boundaryPerm M.1.val M.2)).connectedComponentMk (flagBoundary M.1.val u) := by
  constructor
  · apply reachable_invariant
    intro x y hxy
    rcases hxy.2 with (hxy | hxy) | (hxy | hxy)
    · rw [← hxy, flagBoundary_link]
    · change seam M x = y at hxy
      rw [← hxy, flagBoundary_seam]
    · rw [← hxy, flagBoundary_link]
    · change seam M y = x at hxy
      rw [← hxy, flagBoundary_seam]
  · intro h
    apply SimpleGraph.ConnectedComponent.eq.mp
    rw [flagBoundary_anchor M t, flagBoundary_anchor M u]
    apply reachable_invariant (permGraph (boundaryPerm M.1.val M.2))
      (fun d => (interfaceGraph M.1.val M.2).connectedComponentMk (d, false)) _
      (SimpleGraph.ConnectedComponent.eq.mp h)
    intro d e hde
    rcases hde.2 with hde | hde
    · rw [← hde, boundary_flag_step]
    · rw [← hde, boundary_flag_step]

def boundaryInterfaceEquiv {n : ℕ+} (M : Decorated n) :
    Interface M.1.val M.2 ≃ (permGraph (boundaryPerm M.1.val M.2)).ConnectedComponent :=
  componentEquivOfReachability (interfaceGraph M.1.val M.2)
    (fun t => (permGraph (boundaryPerm M.1.val M.2)).connectedComponentMk (flagBoundary M.1.val t))
    (boundary_interfaces_iff M)
    (fun q => by refine q.ind ?_; intro d; exact ⟨(d, false), rfl⟩)

theorem interfaceCount_boundary {n : ℕ+} (M : Decorated n) :
    interfaceCount M.1.val M.2 = boundaryCount M.1.val M.2 := by
  rw [interfaceCount, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (boundaryInterfaceEquiv M)

theorem interface_euler {n : ℕ+} (M : Decorated n) :
    (interfaceCount M.1.val M.2 : ℤ) = 2 * (k M.1.val M.2 : ℤ) + M.2.card - vertexCount M.1.val := by
  rw [interfaceCount_boundary]
  exact boundary_euler M.1 M.2

#print axioms interface_euler
end CriticalFK.P70

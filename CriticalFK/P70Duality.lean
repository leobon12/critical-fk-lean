import CriticalFK.P70BoundaryInterfaces

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

theorem faceRotation_twice {n : ℕ+} (σ : Rotation n) (d : Dart n) :
    faceRotation (faceRotation σ) d = edgeFlip n (σ (edgeFlip n d)) := rfl

def dualFaceEquiv {n : ℕ+} (σ : Rotation n) : Face (faceRotation σ) ≃ Vertex σ :=
  (nextGraphIso _ _ (edgeFlip n) (fun d => by
    change edgeFlip n (edgeFlip n (σ (edgeFlip n d))) = _
    simp only [edgeFlip_apply, Bool.not_not])).connectedComponentEquiv

theorem dual_cluster_step {n : ℕ+} (σ : Rotation n) (d : Dart n) :
    (clusterGraph (faceRotation σ) Finset.univ).Reachable d (σ d) := by
  have hf := cluster_partialFlip (faceRotation σ) Finset.univ (σ d)
  have hg := cluster_rotation (faceRotation σ) Finset.univ (edgeFlip n (σ d))
  have hgd : faceRotation σ (edgeFlip n (σ d)) = d := by
    change σ.symm (edgeFlip n (edgeFlip n (σ d))) = d
    rw [show edgeFlip n (edgeFlip n (σ d)) = σ d from by simp only [edgeFlip_apply, Bool.not_not]]
    exact σ.symm_apply_apply d
  rw [hgd] at hg
  exact hg.symm.trans (by simpa only [partialFlip, Finset.mem_univ, if_true] using hf.symm)

def dualPlanarMap {n : ℕ+} (M : PlanarMap n) : PlanarMap n :=
  ⟨faceRotation M.val, by
    constructor
    · intro a b
      apply reachable_map (clusterGraph M.val Finset.univ)
        (clusterGraph (faceRotation M.val) Finset.univ) id _ (M.property.1 a b)
      intro x y hxy
      have hs : ∀ x, (clusterGraph (faceRotation M.val) Finset.univ).Reachable x (edgeFlip n x) :=
        fun x => by simpa only [partialFlip, Finset.mem_univ, if_true] using
          cluster_partialFlip (faceRotation M.val) Finset.univ x
      rcases hxy.2 with (h | h) | (h | h)
      · subst y; exact dual_cluster_step M.val x
      · rw [← h.2]; exact hs x
      · subst x; exact (dual_cluster_step M.val y).symm
      · rw [← h.2]; exact (hs y).symm
    · have he := Fintype.card_congr (dualFaceEquiv M.val)
      have hm := M.property.2
      change vertexCount (faceRotation M.val) + vertexCount (faceRotation (faceRotation M.val)) = _
      change vertexCount (faceRotation (faceRotation M.val)) = vertexCount M.val at he
      rw [he]
      omega⟩

theorem partialFlip_compl {n : ℕ+} (A : Finset (Edge n)) (d : Dart n) :
    partialFlip Aᶜ d = edgeFlip n (partialFlip A d) := by
  by_cases hd : d.1 ∈ A <;> simp [partialFlip, hd, edgeFlip_apply]

theorem partialFlip_commute {n : ℕ+} (A : Finset (Edge n)) (d : Dart n) :
    partialFlip A (edgeFlip n d) = edgeFlip n (partialFlip A d) := by
  by_cases hd : d.1 ∈ A <;> simp [partialFlip, hd, edgeFlip_apply]

def boundaryDualEquiv {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) :
    (permGraph (boundaryPerm (faceRotation σ) Aᶜ)).ConnectedComponent ≃
      (permGraph (boundaryPerm σ A).symm).ConnectedComponent :=
  (nextGraphIso _ _ (partialFlipPerm Aᶜ) (fun d => by
    change partialFlip Aᶜ (partialFlip Aᶜ (σ.symm (edgeFlip n d))) =
      σ.symm (partialFlip A (partialFlip Aᶜ d))
    rw [partialFlip_involutive, partialFlip_compl, partialFlip_commute,
      partialFlip_involutive])).connectedComponentEquiv

theorem boundaryCount_dual {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) :
    boundaryCount (faceRotation σ) Aᶜ = boundaryCount σ A := by
  have he := Nat.card_congr (boundaryDualEquiv σ A)
  rw [permGraph_symm] at he
  exact he

theorem interfaceCount_ell {n : ℕ+} (M : Decorated n) :
    interfaceCount M.1.val M.2 = ell M.1.val M.2 := by
  have he := boundary_euler M.1 M.2
  have hd := boundary_euler (dualPlanarMap M.1) M.2ᶜ
  change (boundaryCount (faceRotation M.1.val) M.2ᶜ : ℤ) = _ at hd
  rw [boundaryCount_dual] at hd
  have hp := M.1.property.2
  have hc := Finset.card_add_card_compl M.2
  have hn : Fintype.card (Edge n) = (n : ℕ) := Fintype.card_fin _
  rw [hn] at hc
  rw [interfaceCount_boundary]
  unfold ell dualEdges
  change (boundaryCount M.1.val M.2 : ℤ) =
    2 * (k (faceRotation M.1.val) M.2ᶜ : ℤ) + M.2ᶜ.card - vertexCount (faceRotation M.1.val) at hd
  omega

theorem ell_euler {n : ℕ+} (M : Decorated n) :
    (ell M.1.val M.2 : ℤ) = 2 * (k M.1.val M.2 : ℤ) + M.2.card - vertexCount M.1.val := by
  rw [← interfaceCount_ell]
  exact interface_euler M

#print axioms interfaceCount_ell
end CriticalFK.P70

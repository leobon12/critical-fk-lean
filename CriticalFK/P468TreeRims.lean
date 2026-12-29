import CriticalFK.P468TreeBanks

/-! Boundaries of the old-side disks in the geometric cutting tree. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint MoT IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25

theorem mapped_frontier {g : SphereMap} (hg : Gd g) {S : Set Sph}
    (hS : S ⊆ half) (ho : IsOpen S) (hi : IsOpen (g '' S)) :
    frontier (g '' S) = g '' frontier S := by
  rw [frontier, hi.interior_eq, hg.closure_image (hS.trans subset_closure),
    frontier, ho.interior_eq]
  exact ((hg.inj.mono (closure_mono hS)).image_sdiff_subset subset_closure).symm

theorem old_pocket_full {s : Side} {σ : List ℕ} (hσ : σ ≠ []) {k : ℕ} {ω : Om}
    (hg : TreeGeometry ω) (ho : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)) :
    let p := pk (beadLeft s σ) (beadRight s σ) s k (ω (beadAddress s σ))
    p.first = 0 ∧ p.last = 1 ∧ p.base = s.physicalRay := by
  have hk := bead_child_occupied ho
  apply (hg s σ).one s ?_ |>.2.2 _ hk.1.1 hk.1.2.1
  cases s <;> simp [P289.avoid4, beadLeft, beadRight, hσ, Side.select]

theorem bead_child_region {s : Side} {σ : List ℕ} {i : Ix} {ω : Om}
    (ho : ω ∈ cuttingTree.ex (i :: beadAddress s σ)) :
    cuttingTree.cs (i :: beadAddress s σ) ω = cuttingTree.ch (beadAddress s σ) ω ''
      onSphere (pk (beadLeft s σ) (beadRight s σ) i.1 i.2 (ω (beadAddress s σ))).dom := by
  unfold Tr.cs
  rw [bead_child_chart, image_comp, kd_half (bead_child_occupied ho)]

theorem bead_child_frontier {s : Side} {σ : List ℕ} {i : Ix} {ω : Om}
    (ho : ω ∈ cuttingTree.ex (i :: beadAddress s σ)) :
    frontier (cuttingTree.cs (i :: beadAddress s σ) ω) =
      cuttingTree.ch (beadAddress s σ) ω ''
        frontier (onSphere (pk (beadLeft s σ) (beadRight s σ) i.1 i.2
          (ω (beadAddress s σ))).dom) := by
  rw [bead_child_region ho]
  apply mapped_frontier (cuttingTree_ok.gd (beadAddress s σ) ω)
  · exact fun z hz => (N6_6Region.dom_in (bead_child_occupied ho).1.1 hz).1
  · exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (Opens.isOpen _)
  · rw [← bead_child_region ho]
    exact cuttingTree_ok.cs_open _ _

theorem old_disk_frontier {s : Side} {σ : List ℕ} (hσ : σ ≠ []) {k : ℕ} {ω : Om}
    (hg : TreeGeometry ω) (ho : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)) :
    frontier (cuttingTree.cs ((s, k) :: beadAddress s σ) ω) =
      cuttingTree.ch (beadAddress s σ) ω ''
        ((ω (beadAddress s σ)).run '' Icc 0 1 ∪ closure s.physicalRay) := by
  rw [bead_child_frontier ho, ((hg s σ).shape _ (bead_child_occupied ho).1.1).front]
  obtain ⟨h0, h1, hb⟩ := old_pocket_full hσ hg ho
  rw [h0, h1, hb]

end CriticalFK.P468

#print axioms CriticalFK.P468.old_disk_frontier

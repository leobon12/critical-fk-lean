import CriticalFK.P468TreeRims

/-! Every noninitial bead is bounded in the half-plane. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P468
open P25

theorem first_bead_region {s : Side} {k : ℕ} {ω : Om}
    (ho : ω ∈ cuttingTree.ex (beadAddress s [k])) :
    V (cuttingTree.ch (beadAddress s [k]) ω) =
      points (pk (-1) (-1) s k (ω [])).dom := by
  have hc : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s []) := by
    simpa [beadAddress] using ho
  have he := (cuttingTree_ok.cs_eq _ _).symm.trans (bead_child_region hc)
  change pt '' V (cuttingTree.ch ((s, k) :: beadAddress s []) ω) = id '' _ at he
  simp only [image_id, beadLeft, beadRight, if_pos rfl, beadAddress] at he
  exact (Set.image_injective.mpr OnePoint.coe_injective) he

theorem bead_bounded {s : Side} {σ : List ℕ} (hσ : σ ≠ []) {ω : Om}
    (hg : TreeGeometry ω) (ho : ω ∈ cuttingTree.ex (beadAddress s σ)) :
    Bornology.IsBounded (V (cuttingTree.ch (beadAddress s σ) ω)) := by
  induction σ with
  | nil => exact (hσ rfl).elim
  | cons k σ ih =>
      by_cases he : σ = []
      · subst σ
        have hc : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s []) := by
          simpa [beadAddress] using ho
        have hk := bead_child_occupied hc
        have hthin : s.select (beadLeft s []) (beadRight s []) < avoid 4 := by
          cases s <;> norm_num [beadLeft, beadRight, Side.select, P289.avoid4]
        have hb := ((hg s []).many s hthin).2.1 _ hk.1.1 hk.1.2.1 |>.2.2.1
        rw [first_bead_region ho]
        exact hb
      · have hc : ω ∈ cuttingTree.ex ((s.opp, k) :: beadAddress s σ) := by
          simpa only [beadAddress, if_neg he] using ho
        rw [beadAddress, if_neg he]
        exact (ih he hc.1).subset (cuttingTree_ok.V_mono _ _ ω)

theorem old_disk_bounded {s : Side} {σ : List ℕ} (hσ : σ ≠ []) {k : ℕ} {ω : Om}
    (hg : TreeGeometry ω) (ho : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)) :
    Bornology.IsBounded (V (cuttingTree.ch ((s, k) :: beadAddress s σ) ω)) :=
  (bead_bounded hσ hg ho.1).subset (cuttingTree_ok.V_mono _ _ ω)

end CriticalFK.P468

#print axioms CriticalFK.P468.old_disk_bounded

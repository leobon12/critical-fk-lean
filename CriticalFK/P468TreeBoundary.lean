import CriticalFK.P468TreeCover

/-! Boundaries of odd disks lie on the trunk, the even rims, or the original boundary. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25

theorem odd_bead_old_bank {s : Side} {σ : List ℕ} (hσ : σ ≠ [])
    (he : ¬ Even σ.length) {ω : Om} (hg : TreeGeometry ω) (hp : TreePockets ω)
    (ho : ω ∈ cuttingTree.ex (beadAddress s σ)) :
    cuttingTree.ch (beadAddress s σ) ω '' closure s.physicalRay ⊆
      frontier half ∪ evenRims ω := by
  cases σ with
  | nil => exact (hσ rfl).elim
  | cons k τ =>
    by_cases hτ : τ = []
    · subst τ
      have hk : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s []) := by
        simpa [beadAddress] using ho
      have hoks := bead_child_occupied hk
      have hb := hoks.1.1.2.2.2.2.2.1
      simp only [Pocket.base, bank, hoks.1.2.1] at hb
      have hbank : cuttingTree.ch (beadAddress s [k]) ω '' s.physicalRay ⊆ frontier half := by
        rw [beadAddress, ite_eq_left rfl, bead_child_chart, kd_eq hoks, image_comp]
        change id '' (_ '' _) ⊆ _
        rw [image_id]
        exact hb.trans (by
          intro z hz
          refine ⟨ray_closure hz, ?_⟩
          rintro h
          obtain ⟨x, hx, rfl⟩ := hz
          have hh := interior_subset h
          obtain ⟨w, hw, hwx⟩ := hh
          have hwx' : w = (x : ℂ) := OnePoint.coe_injective hwx
          subst w
          change 0 < (x : ℂ).im at hw
          simpa using hw)
      have hsub : closure s.physicalRay ⊆ closure half := closure_minimal ray_closure isClosed_closure
      have hc := ((cuttingTree_ok.gd (beadAddress s [k]) ω).cont.mono hsub).image_closure
      exact (hc.trans (closure_minimal hbank isClosed_frontier)).trans subset_union_left
    · have hk : ω ∈ cuttingTree.ex ((s.opp, k) :: beadAddress s τ) := by
        simpa only [beadAddress, ite_eq_right hτ] using ho
      have hoks := bead_child_occupied hk
      have hτEven : Even τ.length := by
        simpa only [List.length_cons, Nat.even_add_one, ← Nat.not_even_iff_odd, not_not] using he
      obtain ⟨j, hj⟩ := exists_old_disk hg hp hk.1
      have hbank : cuttingTree.ch (beadAddress s (k :: τ)) ω '' s.physicalRay ⊆
          frontier (cuttingTree.cs ((s, j) :: beadAddress s τ) ω) := by
        rw [beadAddress, ite_eq_right hτ, bead_child_chart, kd_eq hoks, image_comp,
          old_disk_frontier hτ hg hj]
        apply image_mono
        have hb := hoks.1.1.2.2.2.2.2.2.2.1
        have hs : s.opp.opp = s := by cases s <;> rfl
        simp only [bank, hoks.1.2.1, hs] at hb
        rw [hb]
        exact (N9_8.openTrace_part_subset _ _ _).trans subset_union_left
      have hsub : closure s.physicalRay ⊆ closure half := closure_minimal ray_closure isClosed_closure
      have hc := ((cuttingTree_ok.gd (beadAddress s (k :: τ)) ω).cont.mono hsub).image_closure
      exact (hc.trans (closure_minimal hbank isClosed_frontier)).trans
        ((mem_evenRims hτ hτEven hj).trans subset_union_right)

theorem odd_disk_rim_cover {s : Side} {σ : List ℕ} (hσ : σ ≠ [])
    (he : ¬ Even σ.length) {k : ℕ} {ω : Om} (hg : TreeGeometry ω) (hp : TreePockets ω)
    (ho : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)) :
    frontier (cuttingTree.cs ((s, k) :: beadAddress s σ) ω) ⊆
      frontier half ∪ ((ω []).trace ∪ evenRims ω) := by
  rw [old_disk_frontier hσ hg ho, image_union]
  apply union_subset
  · exact (odd_bead_curve hσ he hg hp ho.1).trans subset_union_right
  · exact (odd_bead_old_bank hσ he hg hp ho.1).trans (union_subset_union_right _ subset_union_right)

end CriticalFK.P468

#print axioms CriticalFK.P468.odd_disk_rim_cover

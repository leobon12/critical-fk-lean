import CriticalFK.P468TreeLists
import CriticalFK.P289Geom

/-! The trunk bank and the two ends of every geometric bead. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25

def TreeGeometry (ω : Om) : Prop := ∀ s σ,
  S12G.ChordGeom 4 (fun t => t.select (beadLeft s σ) (beadRight s σ)) (ω (beadAddress s σ))

theorem ae_treeGeometry : ∀ᵐ ω ∂cuttingTree.P, TreeGeometry ω := by
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun σ => ?_
  haveI := fun ν => (cuttingTree_ok ν).prob
  have hg := P289.chord_geometry P289.ord4 (bead_weights s σ).1 (bead_weights s σ).2
  change ∀ᵐ c ∂ln (beadLeft s σ) (beadRight s σ), _ at hg
  rw [← bead_split_law s σ] at hg
  exact (measurePreserving_eval_infinitePi (fun ν => (cuttingTree.S ν).law)
    (beadAddress s σ)).quasiMeasurePreserving.ae hg

theorem bead_child_chart (s : Side) (σ : List ℕ) (i : Ix) (ω : Om) :
    cuttingTree.ch (i :: beadAddress s σ) ω = cuttingTree.ch (beadAddress s σ) ω ∘
      kd (beadLeft s σ) (beadRight s σ) i (ω (beadAddress s σ)) := by
  change cuttingTree.ch (beadAddress s σ) ω ∘ (cuttingTree.S (beadAddress s σ)).kid i _ = _
  rw [bead_split_kid]

theorem bead_child_occupied {s : Side} {σ : List ℕ} {i : Ix} {ω : Om}
    (ho : ω ∈ cuttingTree.ex (i :: beadAddress s σ)) :
    ω (beadAddress s σ) ∈ oks (beadLeft s σ) (beadRight s σ) i := by
  have hh := ho.2
  rwa [bead_split_ok] at hh

theorem bead_bank_trunk (s : Side) {σ : List ℕ} (hσ : σ ≠ []) {ω : Om}
    (ho : ω ∈ cuttingTree.ex (beadAddress s σ)) :
    cuttingTree.ch (beadAddress s σ) ω '' s.opp.physicalRay ⊆ (ω []).trace := by
  induction σ with
  | nil => exact (hσ rfl).elim
  | cons k σ ih =>
      by_cases he : σ = []
      · subst σ
        have hocc : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s []) := by
          simpa [beadAddress] using ho
        have hk := bead_child_occupied hocc
        have hp := hk.1.1
        have hs := hk.1.2.1
        rw [beadAddress, if_pos rfl, bead_child_chart, kd_eq hk, image_comp]
        change id '' (_ '' _) ⊆ _
        rw [image_id]
        have hb := hp.2.2.2.2.2.2.2.1
        rw [hs] at hb
        simp only [bank] at hb
        rw [hb]
        exact N9_8.openTrace_part_subset _ _ _
      · have hk : ω ∈ cuttingTree.ex ((s.opp, k) :: beadAddress s σ) := by
          simpa only [beadAddress, if_neg he] using ho
        have hp := bead_child_occupied hk
        have hs := hp.1.2.1
        rw [beadAddress, if_neg he, bead_child_chart, kd_eq hp, image_comp]
        apply Subset.trans (image_mono ?_) (ih he hk.1)
        have hb := hp.1.1.2.2.2.2.2.1
        simp only [Pocket.base, bank] at hb
        simpa only [hs] using hb

theorem bead_closed_bank_trunk (s : Side) {σ : List ℕ} (hσ : σ ≠ []) {ω : Om}
    (ho : ω ∈ cuttingTree.ex (beadAddress s σ)) :
    cuttingTree.ch (beadAddress s σ) ω '' closure s.opp.physicalRay ⊆ (ω []).trace := by
  have hsub : closure s.opp.physicalRay ⊆ closure half :=
    closure_minimal ray_closure isClosed_closure
  have hi := ((cuttingTree_ok.gd (beadAddress s σ) ω).cont.mono hsub).image_closure
  exact hi.trans (closure_minimal (bead_bank_trunk s hσ ho) (N9_8.isClosed_trace _))

theorem bead_marks_trunk (s : Side) {σ : List ℕ} (hσ : σ ≠ []) {ω : Om}
    (ho : ω ∈ cuttingTree.ex (beadAddress s σ)) :
    cuttingTree.ch (beadAddress s σ) ω (pt 0) ∈ (ω []).trace ∧
      cuttingTree.ch (beadAddress s σ) ω pole ∈ (ω []).trace :=
  ⟨bead_closed_bank_trunk s hσ ho (mem_image_of_mem _ (ChartChoice.zero_mem_closure_ray _)),
    bead_closed_bank_trunk s hσ ho (mem_image_of_mem _ (ChartChoice.pole_mem_closure_ray _))⟩

theorem old_disk_marks {s : Side} {σ : List ℕ} (hσ : σ ≠ []) {k : ℕ} {ω : Om}
    (hg : TreeGeometry ω) (ho : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)) :
    cuttingTree.ch ((s, k) :: beadAddress s σ) ω (pt 0) =
      cuttingTree.ch (beadAddress s σ) ω (pt 0) ∧
    cuttingTree.ch ((s, k) :: beadAddress s σ) ω pole =
      cuttingTree.ch (beadAddress s σ) ω pole := by
  have hk := bead_child_occupied ho
  have hp := hk.1.1
  have hs := hk.1.2.1
  have hw : avoid 4 ≤ s.select (beadLeft s σ) (beadRight s σ) := by
    cases s <;> simp [P289.avoid4, beadLeft, beadRight, hσ, Side.select]
  obtain ⟨h0, h1, _⟩ := (hg s σ).one s hw |>.2.2 _ hp hs
  have hm0 := hp.2.2.2.2.1.1.2.1
  have hm1 := hp.2.2.2.2.1.1.2.2
  have hz : (ω (beadAddress s σ)).run 0 = IGBlueprint.pt 0 := (hg s σ).chord.1
  have hi : (ω (beadAddress s σ)).run 1 = pole := (hg s σ).chord.2.1
  rw [h0, hz] at hm0
  rw [h1, hi] at hm1
  rw [bead_child_chart, kd_eq hk]
  exact ⟨congrArg _ hm0, congrArg _ hm1⟩

theorem old_disk_touches_trunk {s : Side} {σ : List ℕ} (hσ : σ ≠ []) {k : ℕ} {ω : Om}
    (hg : TreeGeometry ω) (ho : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)) :
    cuttingTree.ch ((s, k) :: beadAddress s σ) ω (pt 0) ∈ (ω []).trace ∧
      cuttingTree.ch ((s, k) :: beadAddress s σ) ω pole ∈ (ω []).trace := by
  rw [(old_disk_marks hσ hg ho).1, (old_disk_marks hσ hg ho).2]
  exact bead_marks_trunk s hσ ho.1

end CriticalFK.P468

#print axioms CriticalFK.P468.old_disk_touches_trunk

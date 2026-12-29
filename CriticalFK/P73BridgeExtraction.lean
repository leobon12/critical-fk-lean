import CriticalFK.P73BridgeDisks
import CriticalFK.P73PeelingSums

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {n : ℕ+} {p : ℕ} {T : Decorated n}

theorem bridge_boundary_union (M : PlanarMap n)
    (h : faceOf M (edgeFlip n (root n)) = faceOf M (root n)) :
    boundaryRetained M.val (bridgeRetained n) (root n) ∪
      boundaryRetained M.val (bridgeRetained n) (edgeFlip n (root n)) =
      ((faceDarts M (faceOf M (root n))).erase (root n)).erase (edgeFlip n (root n)) := by
  have hlr : bridgeFaceLabel M (root n) = .inr true := by
    simp [bridgeFaceLabel, bridgeSide_root]
  have hlf : bridgeFaceLabel M (edgeFlip n (root n)) = .inr false := by
    simp [bridgeFaceLabel, h, bridgeSide_flip M h]
  ext a
  have ha : a.1 ∈ bridgeRetained n ↔ a ≠ root n ∧ a ≠ edgeFlip n (root n) := by
    simp only [Finset.mem_compl, Finset.mem_singleton]
    constructor
    · intro hi
      exact ⟨fun he => hi (congrArg Prod.fst he), fun he => hi
        (by simpa only [P70.edgeFlip_apply] using congrArg Prod.fst he)⟩
    · rintro ⟨hr, hf⟩ he
      exact (dart_root_edge a he).elim hr hf
  simp only [Finset.mem_union, boundaryRetained, Finset.mem_filter, Finset.mem_univ, true_and]
  change (a.1 ∈ bridgeRetained n ∧ (bridgeCutPerm M.val).SameCycle (root n) a) ∨
    (a.1 ∈ bridgeRetained n ∧ (bridgeCutPerm M.val).SameCycle (edgeFlip n (root n)) a) ↔ _
  rw [bridgeCutPerm_sameCycle M h, bridgeCutPerm_sameCycle M h, hlr, hlf]
  rw [show Sum.inr true = bridgeFaceLabel M a ↔ bridgeFaceLabel M a = Sum.inr true from eq_comm,
    show Sum.inr false = bridgeFaceLabel M a ↔ bridgeFaceLabel M a = Sum.inr false from eq_comm,
    bridgeFaceLabel_eq_inr, bridgeFaceLabel_eq_inr]
  simp only [ha, Finset.mem_erase, faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
  cases bridgeSide M.val a <;> simp <;> tauto

theorem bridge_boundary_disjoint (M : PlanarMap n)
    (h : faceOf M (edgeFlip n (root n)) = faceOf M (root n)) :
    Disjoint (boundaryRetained M.val (bridgeRetained n) (root n))
      (boundaryRetained M.val (bridgeRetained n) (edgeFlip n (root n))) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have ha' := (Finset.mem_filter.mp ha).2.2
  have hb' := (Finset.mem_filter.mp hb).2.2
  have hr := boundary_cycle_reachable_inv M.val (bridgeRetained n) (ha'.trans hb'.symm)
  exact (bridge_iff_same_face M (root n).1).mpr h.symm hr

theorem bridge_boundary_cards (h : IsDisk p T)
    (hn : faceOf T.1 (edgeFlip n (root n)) = faceOf T.1 (root n)) :
    (boundaryRetained T.1.val (bridgeRetained n) (root n)).card +
      (boundaryRetained T.1.val (bridgeRetained n) (edgeFlip n (root n))).card = p - 2 := by
  rw [← Finset.card_union_of_disjoint (bridge_boundary_disjoint T.1 hn), bridge_boundary_union T.1 hn]
  have hr : root n ∈ faceDarts T.1 (faceOf T.1 (root n)) := by simp [faceDarts]
  have hf : edgeFlip n (root n) ∈ (faceDarts T.1 (faceOf T.1 (root n))).erase (root n) := by
    simp only [Finset.mem_erase, faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨edgeFlip_ne' (root n), hn⟩
  rw [Finset.card_erase_of_mem hf, Finset.card_erase_of_mem hr]
  change faceDegree T.1 (faceOf T.1 (root n)) - 1 - 1 = p - 2
  rw [h.2.1]
  omega

theorem bridge_perimeter_ge_two (h : IsDisk p T)
    (hn : faceOf T.1 (edgeFlip n (root n)) = faceOf T.1 (root n)) : 2 ≤ p := by
  have hs : ({root n, edgeFlip n (root n)} : Finset (Dart n)) ⊆
      faceDarts T.1 (faceOf T.1 (root n)) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [faceDarts, hn]
  have he := Finset.card_le_card hs
  rw [Finset.card_pair (edgeFlip_ne' (root n)).symm] at he
  exact he.trans_eq h.2.1

def bridgeComponentDisk (h : IsDisk p T)
    (hn : faceOf T.1 (edgeFlip n (root n)) = faceOf T.1 (root n)) (a : Dart n)
    (ha : faceOf T.1 a = faceOf T.1 (root n)) :
    Disk (boundaryRetained T.1.val (bridgeRetained n) a).card := by
  let A := bridgeRetained n
  by_cases he : (componentEdges T.1.val A a).Nonempty
  · let r := boundaryEntry T.1.val A a he
    have har := boundaryEntry_cycle T.1.val A a he
    have hr : faceOf T.1 r.val = faceOf T.1 (root n) :=
      (cycle_invariant (bridgeCutPerm T.1.val) (faceOf T.1)
        (bridgeCutPerm_face T.1 hn) har).symm.trans ha
    have hdeg := component_boundary_degree T A r
    rw [← boundaryRetained_eq_of_cycle _ _ har] at hdeg
    exact diskOfDecorated (componentDecoration T A r)
      (hdeg ▸ bridge_component_isDisk h hn r hr)
  · refine .inl ⟨(), ?_⟩
    exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp
      (fun hs => he ((boundaryRetained_nonempty _ _ _).mp hs)))

/-- The two bridge children are ordered by the root and its reversed dart. -/
def extractBridgeData (h : IsDisk p T)
    (hn : faceOf T.1 (edgeFlip n (root n)) = faceOf T.1 (root n)) : BridgeData p := by
  let i := (boundaryRetained T.1.val (bridgeRetained n) (root n)).card
  let j := (boundaryRetained T.1.val (bridgeRetained n) (edgeFlip n (root n))).card
  have hij : i + j = p - 2 := bridge_boundary_cards h hn
  have hp := bridge_perimeter_ge_two h hn
  have hi : i < p - 1 := by omega
  have hj : j = p - 2 - i := by omega
  exact ⟨⟨i, hi⟩, bridgeComponentDisk h hn (root n) rfl,
    hj ▸ bridgeComponentDisk h hn (edgeFlip n (root n)) hn⟩

#print axioms extractBridgeData
end CriticalFK.P73

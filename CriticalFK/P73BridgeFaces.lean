import CriticalFK.P73DiskClass

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv SimpleGraph

variable {n : ℕ+}

abbrev bridgeRetained (n : ℕ+) : Finset (Edge n) := ({(root n).1} : Finset (Edge n))ᶜ

def bridgeCutPerm (σ : Rotation n) : Rotation n := (boundaryPerm σ (bridgeRetained n))⁻¹

theorem boundaryPerm_univ_eq (σ : Rotation n) :
    boundaryPerm σ Finset.univ = (faceRotation σ)⁻¹ := by
  change partialFlip Finset.univ * σ = (σ⁻¹ * edgeFlip n)⁻¹
  rw [partialFlip_univ, mul_inv_rev, inv_inv, flip_inv]

theorem bridgeCutPerm_eq (σ : Rotation n) : bridgeCutPerm σ = faceRotation σ *
    (@Equiv.swap (Dart n) (Classical.decEq _) (root n) (edgeFlip n (root n))) := by
  have he : bridgeRetained n = Finset.univ.erase (root n).1 := by ext i; simp
  rw [bridgeCutPerm, he, boundaryPerm_erase _ _ _ (Finset.mem_univ _),
    boundaryPerm_univ_eq, mul_inv_rev, inv_inv,
    @Equiv.swap_inv (Dart n) (Classical.decEq _) ((root n).1, false) ((root n).1, true)]
  rfl

theorem bridgeCutPerm_face (M : PlanarMap n)
    (h : faceOf M (edgeFlip n (root n)) = faceOf M (root n)) (a : Dart n) :
    faceOf M (bridgeCutPerm M.val a) = faceOf M a := by
  have hf (x : Dart n) : faceOf M (faceRotation M.val x) = faceOf M x :=
    (face_eq_iff_sameCycle M _ _).mpr (Perm.SameCycle.apply_left .rfl)
  rw [bridgeCutPerm_eq, Perm.mul_apply, hf]
  exact @Equiv.apply_swap_eq_self (Dart n) (Face M.val) (Classical.decEq _)
    (faceOf M) (root n) (edgeFlip n (root n)) h.symm a

def bridgeSide (σ : Rotation n) (a : Dart n) : Bool :=
  decide ((clusterGraph σ (bridgeRetained n)).Reachable (root n) a)

theorem bridgeSide_of_reachable (σ : Rotation n) {a b : Dart n}
    (h : (clusterGraph σ (bridgeRetained n)).Reachable a b) : bridgeSide σ a = bridgeSide σ b := by
  unfold bridgeSide
  congr 1
  exact propext ⟨fun ha => ha.trans h, fun hb => hb.trans h.symm⟩

abbrev BridgeFaceLabel (M : PlanarMap n) := {f : Face M.val // f ≠ faceOf M (root n)} ⊕ Bool

def bridgeFaceLabel (M : PlanarMap n) (a : Dart n) : BridgeFaceLabel M :=
  if hf : faceOf M a = faceOf M (root n) then .inr (bridgeSide M.val a)
    else .inl ⟨faceOf M a, hf⟩

theorem bridgeFaceLabel_step (M : PlanarMap n)
    (h : faceOf M (edgeFlip n (root n)) = faceOf M (root n)) (a : Dart n) :
    bridgeFaceLabel M (bridgeCutPerm M.val a) = bridgeFaceLabel M a := by
  have hs := bridgeSide_of_reachable M.val (boundary_cycle_reachable_inv M.val (bridgeRetained n)
    (Perm.SameCycle.apply_right (.rfl : (bridgeCutPerm M.val).SameCycle a a)))
  change bridgeSide M.val a = bridgeSide M.val (bridgeCutPerm M.val a) at hs
  simp only [bridgeFaceLabel, bridgeCutPerm_face M h, ← hs]

theorem bridgeSide_root (σ : Rotation n) : bridgeSide σ (root n) = true := by
  simp only [bridgeSide, decide_eq_true_eq]
  exact .rfl

theorem bridgeSide_flip (M : PlanarMap n)
    (h : faceOf M (edgeFlip n (root n)) = faceOf M (root n)) :
    bridgeSide M.val (edgeFlip n (root n)) = false := by
  simp only [bridgeSide, decide_eq_false_iff_not]
  exact (bridge_iff_same_face M (root n).1).mpr h.symm

theorem bridgeFaceLabel_surjective (M : PlanarMap n)
    (h : faceOf M (edgeFlip n (root n)) = faceOf M (root n)) :
    Function.Surjective (bridgeFaceLabel M) := by
  intro z
  cases z with
  | inl f =>
    obtain ⟨a, ha⟩ := f.val.exists_rep
    have haf : faceOf M a = f.val := ha
    exact ⟨a, by simp [bridgeFaceLabel, haf, f.property]⟩
  | inr b =>
    cases b
    · exact ⟨edgeFlip n (root n), by simp [bridgeFaceLabel, h, bridgeSide_flip M h]⟩
    · exact ⟨root n, by simp [bridgeFaceLabel, bridgeSide_root]⟩

theorem bridgeCutPerm_count (M : PlanarMap n)
    (h : faceOf M (edgeFlip n (root n)) = faceOf M (root n)) :
    cycleCount (bridgeCutPerm M.val) = Fintype.card (Face M.val) + 1 := by
  have he : bridgeRetained n = Finset.univ.erase (root n).1 := by ext i; simp
  rw [bridgeCutPerm, cycleCount_inv, he, boundaryPerm_erase _ _ _ (Finset.mem_univ _)]
  change cycleCount ((@Equiv.swap (Dart n) (Classical.decEq _) (root n)
    (edgeFlip n (root n))) * boundaryPerm M.val Finset.univ) = _
  rw [cycleCount_swap_split _ _ _ (edgeFlip_ne' (root n)).symm]
  · rw [cycleCount_boundary_univ]
    rfl
  · rw [boundaryPerm_univ_eq, Perm.sameCycle_inv]
    exact (face_eq_iff_sameCycle M _ _).mp h.symm

theorem bridgeCutPerm_sameCycle (M : PlanarMap n)
    (h : faceOf M (edgeFlip n (root n)) = faceOf M (root n)) (a b : Dart n) :
    (bridgeCutPerm M.val).SameCycle a b ↔ bridgeFaceLabel M a = bridgeFaceLabel M b := by
  apply sameCycle_iff_label_of_card _ _ (bridgeFaceLabel_step M h) (bridgeFaceLabel_surjective M h)
  rw [bridgeCutPerm_count M h]
  have hp : 0 < Fintype.card (Face M.val) := Fintype.card_pos_iff.mpr ⟨faceOf M (root n)⟩
  simp only [BridgeFaceLabel, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_bool]
  omega

#print axioms bridgeCutPerm_sameCycle
end CriticalFK.P73

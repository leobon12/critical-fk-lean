import CriticalFK.P73BridgeFaces

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {n : ℕ+} {p : ℕ} {T : Decorated n}

theorem bridgeFaceLabel_eq_inl (M : PlanarMap n) (a : Dart n)
    (f : {f : Face M.val // f ≠ faceOf M (root n)}) :
    bridgeFaceLabel M a = .inl f ↔ faceOf M a = f.val := by
  by_cases ha : faceOf M a = faceOf M (root n)
  · simp [bridgeFaceLabel, ha, ne_comm.mp f.property]
  · simp only [bridgeFaceLabel, dif_neg ha, Sum.inl.injEq, Subtype.ext_iff]

theorem bridgeFaceLabel_eq_inr (M : PlanarMap n) (a : Dart n) (b : Bool) :
    bridgeFaceLabel M a = .inr b ↔
      faceOf M a = faceOf M (root n) ∧ bridgeSide M.val a = b := by
  by_cases ha : faceOf M a = faceOf M (root n) <;> simp [bridgeFaceLabel, ha]

theorem bridge_other_face_retained (M : PlanarMap n)
    (h : faceOf M (edgeFlip n (root n)) = faceOf M (root n)) (a : Dart n)
    (ha : faceOf M a ≠ faceOf M (root n)) : a.1 ∈ bridgeRetained n := by
  simp only [Finset.mem_compl, Finset.mem_singleton]
  intro he
  rcases dart_root_edge a he with rfl | rfl
  · exact ha rfl
  · exact ha h

theorem bridge_component_face_label
    (hn : faceOf T.1 (edgeFlip n (root n)) = faceOf T.1 (root n))
    (r : retainedDarts (bridgeRetained n))
    (a b : Dart (submapSize _ (componentRoot T.1.val (bridgeRetained n) r))) :
    faceOf (componentDecoration T _ r).1 a = faceOf (componentDecoration T _ r).1 b ↔
      bridgeFaceLabel T.1 (componentDart T _ r a).val =
        bridgeFaceLabel T.1 (componentDart T _ r b).val := by
  change faceOf (componentMap T.1 _ r) a = faceOf (componentMap T.1 _ r) b ↔ _
  rw [component_face_iff]
  exact bridgeCutPerm_sameCycle T.1 hn _ _

theorem bridge_component_old_face
    (hn : faceOf T.1 (edgeFlip n (root n)) = faceOf T.1 (root n))
    (r : retainedDarts (bridgeRetained n))
    (a : Dart (submapSize _ (componentRoot T.1.val (bridgeRetained n) r)))
    (f : {f : Face T.1.val // f ≠ faceOf T.1 (root n)})
    (ha : bridgeFaceLabel T.1 (componentDart T _ r a).val = .inl f) :
    (∀ b, faceOf (componentDecoration T _ r).1 b = faceOf (componentDecoration T _ r).1 a ↔
      faceOf T.1 (componentDart T _ r b).val = f.val) ∧
    (∀ b, faceOf T.1 b = f.val → ∃ d, (componentDart T _ r d).val = b) := by
  constructor
  · intro b
    rw [bridge_component_face_label hn, ha, bridgeFaceLabel_eq_inl]
  · intro b hbf
    have hbr := bridge_other_face_retained T.1 hn b (hbf ▸ f.property)
    have hab : (bridgeCutPerm T.1.val).SameCycle (componentDart T _ r a).val b :=
      (bridgeCutPerm_sameCycle T.1 hn _ _).mpr
        (ha.trans ((bridgeFaceLabel_eq_inl T.1 b f).mpr hbf).symm)
    have hrb := (component_dart_reachable T _ r a).trans
      (boundary_cycle_reachable_inv _ _ hab)
    let b' : retainedDarts (componentEdges T.1.val (bridgeRetained n) r.val) :=
      ⟨b, (mem_componentEdges _ _ _ _).mpr ⟨hbr, hrb⟩⟩
    exact ⟨(componentDart T _ r).symm b', congrArg Subtype.val
      ((componentDart T _ r).apply_symm_apply b')⟩

theorem bridge_component_isDisk (h : IsDisk p T)
    (hn : faceOf T.1 (edgeFlip n (root n)) = faceOf T.1 (root n))
    (r : retainedDarts (bridgeRetained n))
    (hr : faceOf T.1 r.val = faceOf T.1 (root n)) :
    IsDisk (faceDegree (componentDecoration T _ r).1
      (faceOf (componentDecoration T _ r).1 (root _))) (componentDecoration T _ r) := by
  let A := bridgeRetained n
  let C := componentDecoration T A r
  have hf (a : Dart (submapSize _ (componentRoot T.1.val A r))) :
      a ∈ faceDarts C.1 (faceOf C.1 (root _)) ↔
        faceOf T.1 (componentDart T A r a).val = faceOf T.1 (root n) := by
    simp only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [bridge_component_face_label hn, component_dart_root]
    have her : bridgeFaceLabel T.1 r.val = .inr (bridgeSide T.1.val r.val) := by
      simp [bridgeFaceLabel, hr]
    rw [her, bridgeFaceLabel_eq_inr]
    have hs := bridgeSide_of_reachable T.1.val (component_dart_reachable T A r a)
    dsimp only [A] at hs ⊢
    simp only [hs, and_true]
  refine ⟨Finset.card_pos.mpr ⟨root _, by simp [faceDarts]⟩, rfl, ?_, ?_, ?_⟩
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha, hax⟩ := Finset.mem_filter.mp ha
    exact crossed_not_boundary h ((normalized_crossed T _ _ _ a).mp hax) ((hf a).mp ha)
  · intro f hfr
    obtain ⟨a, rfl⟩ := f.exists_rep
    change faceOf C.1 a ≠ faceOf C.1 (root _) at hfr
    change faceDegree C.1 (faceOf C.1 a) = 3 ∧ crossedDegree C (faceOf C.1 a) = 2
    cases he : bridgeFaceLabel T.1 (componentDart T A r a).val with
    | inl f =>
      obtain ⟨heq, hsurj⟩ := bridge_component_old_face hn r a f he
      have hcounts := normalized_face_counts T _ _
        (componentEdges_connected T.1.val A r.val) a f.val heq hsurj
      exact ⟨hcounts.1.trans (h.2.2.2.1 f.val f.property).1,
        hcounts.2.trans (h.2.2.2.1 f.val f.property).2⟩
    | inr d =>
      have ham := (hf a).mpr ((bridgeFaceLabel_eq_inr T.1 _ d).mp he).1
      exact (hfr (by simpa only [faceDarts, Finset.mem_filter, Finset.mem_univ,
        true_and] using ham)).elim
  · obtain ⟨c, hc, hb⟩ := h.2.2.2.2
    refine ⟨fun a => c (componentDart T A r a).val,
      normalized_coloring T _ _ (componentEdges_connected T.1.val A r.val) hc, ?_⟩
    intro a ha
    exact hb _ (by
      simp only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hf a).mp ha)

#print axioms bridge_component_isDisk
end CriticalFK.P73

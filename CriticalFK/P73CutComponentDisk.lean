import CriticalFK.P73CutComponentData

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {n : ℕ+} {p : ℕ} {T : Decorated n}

theorem root_cut_component_isDisk (h : IsDisk p T) {c : Dart n → Bool}
    (hc : IsColoring T c)
    (hb : ∀ a ∈ faceDarts T.1 (faceOf T.1 (root n)), c a = true)
    (L : TriangleLoop T)
    (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L)
    (r : retainedDarts (rootLoopRemoved T L)ᶜ) (b : Bool)
    (hr : rootCutLabel T L c r.val = .inr b) :
    IsDisk (faceDegree (componentDecoration T _ r).1
      (faceOf (componentDecoration T _ r).1 (root _))) (componentDecoration T _ r) := by
  let A := (rootLoopRemoved T L)ᶜ
  let C := componentDecoration T A r
  have hb0 : c (root n) = true := hb _ (by simp [faceDarts])
  have hf (a : Dart (submapSize _ (componentRoot T.1.val A r))) :
      a ∈ faceDarts C.1 (faceOf C.1 (root _)) ↔
        rootCutLabel T L c (componentDart T A r a).val = .inr b := by
    simp only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [root_cut_component_face_label h hc hb0 L hL, component_dart_root, hr]
  refine ⟨Finset.card_pos.mpr ⟨root _, by simp [faceDarts]⟩, rfl, ?_, ?_, ?_⟩
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha, hax⟩ := Finset.mem_filter.mp ha
    have ham := componentEdges_subset T.1.val A r.val (componentDart T A r a).property
    exact rootCutLabel_uncrossed h L c _ ham b ((hf a).mp ha)
      ((normalized_crossed T _ _ _ a).mp hax)
  · intro f hfr
    obtain ⟨a, rfl⟩ := f.exists_rep
    change faceOf C.1 a ≠ faceOf C.1 (root _) at hfr
    change faceDegree C.1 (faceOf C.1 a) = 3 ∧ crossedDegree C (faceOf C.1 a) = 2
    cases he : rootCutLabel T L c (componentDart T A r a).val with
    | inl f =>
      obtain ⟨heq, hsurj⟩ := root_cut_component_old_face h hc hb0 L hL r a f he
      have hcounts := normalized_face_counts T _ _ (componentEdges_connected T.1.val A r.val) a f.val heq hsurj
      have hne : f.val ≠ faceOf T.1 (root n) := by
        exact fun he => f.property (Finset.mem_insert.mpr (Or.inl he))
      exact ⟨hcounts.1.trans (h.2.2.2.1 f.val hne).1,
        hcounts.2.trans (h.2.2.2.1 f.val hne).2⟩
    | inr d =>
      have hdb := root_cut_component_same_side h hc hb0 L hL r b hr a d he
      have ham := (hf a).mpr (he.trans (congrArg Sum.inr hdb))
      exact (hfr (by simpa only [faceDarts, Finset.mem_filter, Finset.mem_univ,
        true_and] using ham)).elim
  · have hc' := normalized_coloring T (componentEdges T.1.val A r.val)
        (componentRoot T.1.val A r) (componentEdges_connected T.1.val A r.val) hc
    cases b
    · refine ⟨fun a => !(c (componentDart T A r a).val), coloring_not hc', ?_⟩
      intro a ha
      have hca := rootCutLabel_color h L c hb _ false ((hf a).mp ha)
      simp only [hca, Bool.not_false]
    · refine ⟨fun a => c (componentDart T A r a).val, hc', ?_⟩
      intro a ha
      exact rootCutLabel_color h L c hb _ true ((hf a).mp ha)

#print axioms root_cut_component_isDisk
end CriticalFK.P73

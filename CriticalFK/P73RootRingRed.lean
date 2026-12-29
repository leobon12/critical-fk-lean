import CriticalFK.P73RootRingBlue
import CriticalFK.P73RetainedCongr

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv P84

variable {n : ℕ+} {p k l : ℕ} {T : Decorated n} (h : IsDisk p T)
  {c : Dart n → Bool} (hc : IsColoring T c)
  (hb : ∀ a ∈ faceDarts T.1 (faceOf T.1 (root n)), c a = true)
  (L : TriangleLoop T) (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L)
  (H : RootRing T L c k l) (hk : 0 < k)

include h hc hb in
theorem RootRing.red_retained (hl : 0 < l) :
    (H.G.p⁻¹ (H.G.r ⟨0,by omega⟩)).val.1 ∈ (rootLoopRemoved T L)ᶜ ∧
      rootCutLabel T L c (H.G.p⁻¹ (H.G.r ⟨0,by omega⟩)).val = .inr false := by
  have hred : H.G.HasRed := by
    obtain ⟨i,hi⟩ := (word_red H.word.val).mpr hl
    exact ⟨i, H.w ▸ hi⟩
  obtain ⟨j,hj,he⟩ := ring_red_root H.G ⟨0,by omega⟩ hred
  rw [he, root_cut_retained_label h]
  have hjc : c (H.G.base j).val = false := (H.base_color j).trans hj
  refine ⟨Or.inl ⟨H.base_face j,H.base_cross j,hjc⟩, ?_, ?_⟩
  · intro he
    have ht := hb (root n) (by simp [faceDarts])
    rw [he, ht] at hjc
    cases hjc
  · intro he
    have ht := root_base_blue h hc (hb _ (by simp [faceDarts]))
    rw [he, ht] at hjc
    cases hjc

include h hc hb hL in
theorem red_full_component_encoding (r : retainedDarts (loopEdgeSet T L)ᶜ)
    (hr : rootCutLabel T L c r.val = .inr false)
    (ha : r.val.1 ∈ (rootLoopRemoved T L)ᶜ) :
    ∃ E : Disk (loopBaseCount h c L false),
      ∃ e : DiskDart E ≃ retainedDarts (componentEdges T.1.val (loopEdgeSet T L)ᶜ r.val),
        Iso (dA E) (dP E) (diskCrossed E)
          (submapFlip (componentEdges T.1.val (loopEdgeSet T L)ᶜ r.val))
          (submapBoundary T.1.val (componentEdges T.1.val (loopEdgeSet T L)ᶜ r.val))
          (fun x => x.val.1 ∈ T.2) e ∧
        ∀ m, ∃ d, boundaryDart E m = some d ∧
          componentDartInclusion T.1.val (loopEdgeSet T L)ᶜ r.val (e d) =
            (submapBoundary T.1.val (loopEdgeSet T L)ᶜ)^[m] r := by
  have hb0 := hb (root n) (by simp [faceDarts])
  have hs := root_cut_sides_distinct h hc hb0 L hL (root n) r.val
    (rootCutLabel_boundary h L c _ rfl) hr
  have hB := other_component_unchanged h hc hb0 L hL r.val (fun hh => hs hh.symm)
  obtain ⟨E,e,he,hbd⟩ := red_component_encoding h hc hb L hL ⟨r.val,ha⟩ hr
  let f := retainedCongr hB.symm
  have hf := retainedCongr_iso hB.symm T.1.val (fun x => x.1 ∈ T.2)
  refine ⟨E,e.trans f,he.trans hf,?_⟩
  intro m
  obtain ⟨d,hd,hde⟩ := hbd m
  refine ⟨d,hd,?_⟩
  have hrot : Function.Semiconj (fun x => componentDartInclusion T.1.val (loopEdgeSet T L)ᶜ r.val (f x))
      (submapBoundary T.1.val (componentEdges T.1.val (rootLoopRemoved T L)ᶜ r.val))
      (submapBoundary T.1.val (loopEdgeSet T L)ᶜ) := by
    intro x
    exact (congrArg (componentDartInclusion T.1.val (loopEdgeSet T L)ᶜ r.val) (hf.face x)).trans
      (component_boundary_semiconj T.1.val (loopEdgeSet T L)ᶜ r.val (f x))
  exact (congrArg (fun x => componentDartInclusion T.1.val (loopEdgeSet T L)ᶜ r.val (f x)) hde).trans
    (hrot.iterate_right m _)

include h hc hb hL in
theorem red_zero_empty (hz : loopBaseCount h c L false = 0) (a : Dart n)
    (ha : rootCutLabel T L c a = .inr false) :
    ¬ (componentEdges T.1.val (loopEdgeSet T L)ᶜ a).Nonempty := by
  have hb0 := hb (root n) (by simp [faceDarts])
  have hs := root_cut_sides_distinct h hc hb0 L hL (root n) a
    (rootCutLabel_boundary h L c _ rfl) ha
  rw [other_component_unchanged h hc hb0 L hL a (fun hh => hs hh.symm),
    ← boundaryRetained_nonempty, ← Finset.card_pos]
  rw [root_cut_boundary_card h hc hb0 L hL a false ha]
  simpa only [Bool.false_eq_true, if_false, hz] using (Nat.lt_irrefl 0)

#print axioms red_full_component_encoding
#print axioms red_zero_empty
end CriticalFK.P73

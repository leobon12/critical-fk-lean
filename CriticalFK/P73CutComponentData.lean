import CriticalFK.P73CutComponents
import CriticalFK.P73RootCutLabels
import CriticalFK.P73FaceTransfer

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {n : ℕ+} {p : ℕ} {T : Decorated n}

abbrev componentDecoration (T : Decorated n) (A : Finset (Edge n)) (r : retainedDarts A) :=
  normalizedDecoration T (componentEdges T.1.val A r.val) (componentRoot T.1.val A r)
    (componentEdges_connected T.1.val A r.val)

abbrev componentDart (T : Decorated n) (A : Finset (Edge n)) (r : retainedDarts A) :=
  submapDartEquiv (componentEdges T.1.val A r.val) (componentRoot T.1.val A r)

theorem component_dart_reachable (T : Decorated n) (A : Finset (Edge n)) (r : retainedDarts A)
    (a : Dart (submapSize _ (componentRoot T.1.val A r))) :
    (clusterGraph T.1.val A).Reachable r.val (componentDart T A r a).val :=
  ((mem_componentEdges _ _ _ _).mp (componentDart T A r a).property).2

theorem component_dart_root (T : Decorated n) (A : Finset (Edge n)) (r : retainedDarts A) :
    (componentDart T A r (root _)).val = r.val := by
  rw [componentDart, submapDartEquiv_root]
  rfl

theorem root_cut_component_face_label (h : IsDisk p T) {c : Dart n → Bool}
    (hc : IsColoring T c) (hb : c (root n) = true) (L : TriangleLoop T)
    (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L)
    (r : retainedDarts (rootLoopRemoved T L)ᶜ)
    (a b : Dart (submapSize _ (componentRoot T.1.val (rootLoopRemoved T L)ᶜ r))) :
    faceOf (componentDecoration T _ r).1 a = faceOf (componentDecoration T _ r).1 b ↔
      rootCutLabel T L c (componentDart T _ r a).val =
        rootCutLabel T L c (componentDart T _ r b).val := by
  change faceOf (componentMap T.1 _ r) a = faceOf (componentMap T.1 _ r) b ↔ _
  rw [component_face_iff]
  exact rootLoopCutPerm_sameCycle h hc hb L hL _ _

theorem root_cut_component_same_side (h : IsDisk p T) {c : Dart n → Bool}
    (hc : IsColoring T c) (hb : c (root n) = true) (L : TriangleLoop T)
    (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L)
    (r : retainedDarts (rootLoopRemoved T L)ᶜ) (b : Bool)
    (hr : rootCutLabel T L c r.val = .inr b)
    (a : Dart (submapSize _ (componentRoot T.1.val (rootLoopRemoved T L)ᶜ r)))
    (d : Bool) (ha : rootCutLabel T L c (componentDart T _ r a).val = .inr d) : d = b := by
  have hh := component_dart_reachable T _ r a
  cases b <;> cases d
  · rfl
  · exact (root_cut_sides_distinct h hc hb L hL _ _ ha hr hh.symm).elim
  · exact (root_cut_sides_distinct h hc hb L hL _ _ hr ha hh).elim
  · rfl

theorem root_cut_component_old_face (h : IsDisk p T) {c : Dart n → Bool}
    (hc : IsColoring T c) (hb : c (root n) = true) (L : TriangleLoop T)
    (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L)
    (r : retainedDarts (rootLoopRemoved T L)ᶜ)
    (a : Dart (submapSize _ (componentRoot T.1.val (rootLoopRemoved T L)ᶜ r)))
    (f : {f : Face T.1.val // f ∉ insert (faceOf T.1 (root n)) (loopFaceSet T L)})
    (ha : rootCutLabel T L c (componentDart T _ r a).val = .inl f) :
    (∀ b, faceOf (componentDecoration T _ r).1 b = faceOf (componentDecoration T _ r).1 a ↔
      faceOf T.1 (componentDart T _ r b).val = f.val) ∧
    (∀ b, faceOf T.1 b = f.val → ∃ d, (componentDart T _ r d).val = b) := by
  constructor
  · intro b
    rw [root_cut_component_face_label h hc hb L hL, ha, rootCutLabel_eq_inl]
  · intro b hbf
    have hbr := root_cut_other_face_retained T L hL b (hbf ▸ f.property)
    have hab : (rootLoopCutPerm T L).SameCycle (componentDart T _ r a).val b :=
      (rootLoopCutPerm_sameCycle h hc hb L hL _ _).mpr
        (ha.trans ((rootCutLabel_eq_inl T L c b f).mpr hbf).symm)
    have hrb := (component_dart_reachable T _ r a).trans
      (boundary_cycle_reachable_inv _ _ hab)
    let b' : retainedDarts (componentEdges T.1.val (rootLoopRemoved T L)ᶜ r.val) :=
      ⟨b, (mem_componentEdges _ _ _ _).mpr ⟨hbr, hrb⟩⟩
    exact ⟨(componentDart T _ r).symm b', congrArg Subtype.val
      ((componentDart T _ r).apply_symm_apply b')⟩

#print axioms root_cut_component_old_face
end CriticalFK.P73

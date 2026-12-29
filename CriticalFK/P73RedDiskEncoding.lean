import CriticalFK.P73RootChord
import CriticalFK.P73RetainedComponents

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv P84

variable {n : ℕ+}

theorem normalized_disk_encoding (T : Decorated n) (B : Finset (Edge n)) (r : retainedDarts B)
    (hc : ∀ a b, (submapGraph T.1.val B).Reachable a b) {q : ℕ}
    (h : IsDisk q (normalizedDecoration T B r hc)) :
    ∃ D : Disk q, ∃ e : DiskDart D ≃ retainedDarts B,
      Iso (dA D) (dP D) (diskCrossed D) (submapFlip B) (submapBoundary T.1.val B)
        (fun x => x.val.1 ∈ T.2) e ∧
      ∀ m, ∃ d, boundaryDart D m = some d ∧ e d = (submapBoundary T.1.val B)^[m] r := by
  let C := normalizedDecoration T B r hc
  let D := diskOfDecorated C h
  obtain ⟨f,hfroot,hfflip,hfrot,hfcross⟩ := representative_mk_isom C
  let e := f.trans (submapDartEquiv B r)
  have hf' : Function.Semiconj f (faceRotation (representative (Quotient.mk (mapSetoid _) C)).1.val)
      (faceRotation C.1.val) := by
    intro x
    have hrot : Function.Semiconj f (representative (Quotient.mk (mapSetoid _) C)).1.val C.1.val := hfrot
    have hi := hrot.inverses_right (representative (Quotient.mk (mapSetoid _) C)).1.val.right_inv C.1.val.left_inv
    exact (hi _).trans (congrArg C.1.val.symm (hfflip x))
  have heflip : Function.Semiconj e (dA D) (submapFlip B) := by
    intro x
    change submapDartEquiv B r (f (edgeFlip _ x)) = _
    rw [hfflip, submapDartEquiv_flip]
    rfl
  have heface : Function.Semiconj e (dP D) (submapBoundary T.1.val B) := by
    intro x
    change submapDartEquiv B r (f (faceRotation _ x)) = _
    rw [hf']
    exact normalizedFace_congr T.1.val B r _
  refine ⟨D, e, ⟨heflip, heface, ?_⟩, ?_⟩
  · intro x
    exact (hfcross x).trans (normalized_crossed T B r hc (f x))
  · intro m
    refine ⟨_, rfl, ?_⟩
    have he := heface.iterate_right m (root _)
    have heroot : e (root (submapSize B r)) = r := by
      change submapDartEquiv B r (f (root _)) = r
      rw [hfroot, submapDartEquiv_root]
    exact he.trans (congrArg ((submapBoundary T.1.val B)^[m]) heroot)

variable {p : ℕ} {T : Decorated n} (h : IsDisk p T)
  {c : Dart n → Bool} (hc : IsColoring T c)
  (hb : ∀ a ∈ faceDarts T.1 (faceOf T.1 (root n)), c a = true)
  (L : TriangleLoop T) (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L)

include h hc hb hL in
theorem red_component_encoding (r : retainedDarts (rootLoopRemoved T L)ᶜ)
    (hr : rootCutLabel T L c r.val = .inr false) :
    ∃ D : Disk (loopBaseCount h c L false),
      ∃ e : DiskDart D ≃ retainedDarts (componentEdges T.1.val (rootLoopRemoved T L)ᶜ r.val),
        Iso (dA D) (dP D) (diskCrossed D)
          (submapFlip (componentEdges T.1.val (rootLoopRemoved T L)ᶜ r.val))
          (submapBoundary T.1.val (componentEdges T.1.val (rootLoopRemoved T L)ᶜ r.val))
          (fun x => x.val.1 ∈ T.2) e ∧
        ∀ m, ∃ d, boundaryDart D m = some d ∧
          e d = (submapBoundary T.1.val (componentEdges T.1.val (rootLoopRemoved T L)ᶜ r.val))^[m]
            (componentRoot T.1.val (rootLoopRemoved T L)ᶜ r) := by
  have hd := root_cut_component_isDisk h hc hb L hL r false hr
  have hdeg := component_boundary_degree T (rootLoopRemoved T L)ᶜ r
  rw [root_cut_boundary_card h hc (hb _ (by simp [faceDarts])) L hL r.val false hr] at hdeg
  rw [hdeg] at hd
  exact normalized_disk_encoding T _ _ (componentEdges_connected _ _ _) hd

#print axioms red_component_encoding
end CriticalFK.P73

import CriticalFK.P73CapToChord

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv P84

variable {n : ℕ+} {p : ℕ} {T : Decorated n} (h : IsDisk p T)
  {c : Dart n → Bool} (hc : IsColoring T c)
  (hb : ∀ a ∈ faceDarts T.1 (faceOf T.1 (root n)), c a = true)
  (L : TriangleLoop T) (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L)

include h hc hb hL in
theorem root_chord_encoding :
    ∃ q : ℕ, ∃ D : Disk q, ∃ k : ℕ, 0 < k ∧ k ≤ q+1 ∧
      ∃ e : ChordDart D ≃ retainedDarts (componentEdges T.1.val (loopEdgeSet T L)ᶜ (root n)),
        Iso (chordFlip D) (chordFace D k) (chordCrossed D)
          (submapFlip (componentEdges T.1.val (loopEdgeSet T L)ᶜ (root n)))
          (submapBoundary T.1.val (componentEdges T.1.val (loopEdgeSet T L)ᶜ (root n)))
          (fun x => x.val.1 ∈ T.2) e ∧ (e (.inl (.inr ()))).val = root n := by
  let A := (rootLoopRemoved T L)ᶜ
  let B := componentEdges T.1.val A (root n)
  let C := componentEdges T.1.val (loopEdgeSet T L)ᶜ (root n)
  have hb0 := hb (root n) (by simp [faceDarts])
  have hC : C = insert (root n).1 B := root_component_insert h hc hb0 L hL
  have hrB : (root n).1 ∉ B := by
    intro hm
    have hm' := componentEdges_subset T.1.val A (root n) hm
    simpa [A, rootLoopRemoved] using hm'
  have hs : ¬ (submapBoundary T.1.val (insert (root n).1 B)).SameCycle (insertedRoot B (root n))
      (submapFlip (insert (root n).1 B) (insertedRoot B (root n))) := by
    have hh : ∀ (C' : Finset (Edge n)) (he : C' = C) (r : retainedDarts C') (hr : r.val = root n),
        ¬ (submapBoundary T.1.val C').SameCycle r (submapFlip C' r) := by
      intro C' he r hr
      subst C'
      rw [component_boundary_sameCycle, Perm.sameCycle_inv]
      change ¬ (boundaryPerm T.1.val (loopEdgeSet T L)ᶜ).SameCycle r.val (edgeFlip n r.val)
      rw [hr]
      exact root_loop_distinct_cycles h L hL
    exact hh _ hC.symm _ rfl
  obtain ⟨q, D, ⟨H⟩⟩ := root_cap_encoding h hc hb L hL
  obtain ⟨k, hk, hle, e, he, hr⟩ := chord_of_capSubset B (root n) hrB T.1.val
    (fun x => x.1 ∈ T.2) (root_flip_not_crossed h) hs D H
  have hh : ∀ (C' : Finset (Edge n)), C' = insert (root n).1 B →
      ∃ e : ChordDart D ≃ retainedDarts C',
        Iso (chordFlip D) (chordFace D k) (chordCrossed D) (submapFlip C') (submapBoundary T.1.val C')
          (fun x => x.val.1 ∈ T.2) e ∧ (e (.inl (.inr ()))).val = root n := by
    intro C' hh
    subst C'
    exact ⟨e, he, hr⟩
  exact ⟨q, D, k, hk, hle, hh C hC⟩

#print axioms root_chord_encoding
end CriticalFK.P73

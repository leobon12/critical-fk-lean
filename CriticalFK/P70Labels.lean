import CriticalFK.P70VertexComponents

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

abbrev TutteEdge (n : ℕ+) := Dart n ⊕ Edge n

def edgeSideEquiv {n : ℕ+} (M : Decorated n) : TutteEdge n × Bool ≃ TutteSide M where
  toFun
    | (.inl d, false) => .inl (d, false)
    | (.inl d, true) => .inl (M.1.val d, true)
    | (.inr e, b) => .inr ((triangleEquivDart M).symm (e, b))
  invFun
    | .inl (d, false) => (.inl d, false)
    | .inl (d, true) => (.inl (M.1.val.symm d), true)
    | .inr q => (.inr ((triangleEquivDart M q).1), (triangleEquivDart M q).2)
  left_inv a := by
    rcases a with ⟨d | e, b⟩ <;> cases b <;> simp
  right_inv a := by
    cases a with
    | inl t => rcases t with ⟨d, b⟩; cases b <;> simp
    | inr q => simp

theorem edgeSideEquiv_flip {n : ℕ+} (M : Decorated n) (a : TutteEdge n × Bool) :
    edgeSideEquiv M (a.1, !a.2) = tutteFlip M (edgeSideEquiv M a) := by
  rcases a with ⟨d | e, b⟩
  · cases b <;> simp [edgeSideEquiv, tutteFlip, across_one]
  · apply congrArg Sum.inr
    apply (triangleEquivDart M).injective
    change (triangleEquivDart M) ((triangleEquivDart M).symm (e, !b)) =
      (triangleFlag M (triangleOf M (otherSeam M
        (triangleFlag M ((triangleEquivDart M).symm (e, b)))))).1
    rw [triangleFlag_otherSeam]
    change _ = edgeFlip n (triangleEquivDart M ((triangleEquivDart M).symm (e, b)))
    simp [edgeFlip_apply]

def tutteEdges (n : ℕ+) : ℕ+ := ⟨3 * (n : ℕ), Nat.mul_pos (by decide) n.property⟩

def tutteEdgeLabel (n : ℕ+) : Fin (tutteEdges n : ℕ) ≃ TutteEdge n :=
  let e := Fintype.equivOfCardEq (α := Fin (tutteEdges n : ℕ)) (β := TutteEdge n)
    (by
      change Fintype.card (Fin (3 * (n : ℕ))) =
        Fintype.card ((Fin (n : ℕ) × Bool) ⊕ Fin (n : ℕ))
      simp; omega)
  e.trans (Equiv.swap (e ⟨0, (tutteEdges n).property⟩) (.inl (root n)))

theorem tutteEdgeLabel_root (n : ℕ+) :
    tutteEdgeLabel n ⟨0, (tutteEdges n).property⟩ = .inl (root n) := by
  simp [tutteEdgeLabel]

def tutteDartLabel {n : ℕ+} (M : Decorated n) : Dart (tutteEdges n) ≃ TutteSide M :=
  (Equiv.prodCongr (tutteEdgeLabel n) (Equiv.refl Bool)).trans (edgeSideEquiv M)

theorem tutteDartLabel_flip {n : ℕ+} (M : Decorated n) (a : Dart (tutteEdges n)) :
    tutteDartLabel M (edgeFlip (tutteEdges n) a) = tutteFlip M (tutteDartLabel M a) := by
  rw [edgeFlip_apply]
  exact edgeSideEquiv_flip M (tutteEdgeLabel n a.1, a.2)

theorem tutteDartLabel_root {n : ℕ+} (M : Decorated n) :
    tutteDartLabel M (root (tutteEdges n)) = .inl (root n, false) := by
  change edgeSideEquiv M (tutteEdgeLabel n ⟨0, _⟩, false) = _
  rw [tutteEdgeLabel_root]
  rfl

def tutteRotation {n : ℕ+} (M : Decorated n) : Rotation (tutteEdges n) :=
  ((tutteDartLabel M).trans (tutteRotate M)).trans (tutteDartLabel M).symm

theorem tutteDartLabel_rotation {n : ℕ+} (M : Decorated n) (a : Dart (tutteEdges n)) :
    tutteDartLabel M (tutteRotation M a) = tutteRotate M (tutteDartLabel M a) := by
  exact (tutteDartLabel M).apply_symm_apply _

theorem tutteDartLabel_face {n : ℕ+} (M : Decorated n) (a : Dart (tutteEdges n)) :
    tutteDartLabel M (faceRotation (tutteRotation M) a) = tutteNext M (tutteDartLabel M a) := by
  apply (tutteRotate M).injective
  rw [← tutteDartLabel_rotation]
  change tutteDartLabel M (tutteRotation M ((tutteRotation M).symm (edgeFlip _ a))) = _
  rw [Equiv.apply_symm_apply, tutteDartLabel_flip, tutteRotate_apply, tutteNext_cube]

def tutteCrossed {n : ℕ+} (_M : Decorated n) : Finset (Edge (tutteEdges n)) :=
  Finset.univ.filter (fun e => (tutteEdgeLabel n e).isLeft)

theorem tutteDartLabel_crossed {n : ℕ+} (M : Decorated n) (a : Dart (tutteEdges n)) :
    a.1 ∈ tutteCrossed M ↔ ∃ t, tutteDartLabel M a = .inl t := by
  rcases a with ⟨d, b⟩
  simp only [tutteCrossed, Finset.mem_filter, Finset.mem_univ, true_and]
  change (tutteEdgeLabel n d).isLeft = true ↔
    ∃ t, edgeSideEquiv M (tutteEdgeLabel n d, b) = .inl t
  cases h : tutteEdgeLabel n d <;> cases b <;> simp [edgeSideEquiv]

#print axioms tutteDartLabel_flip
#print axioms tutteDartLabel_face
end CriticalFK.P70

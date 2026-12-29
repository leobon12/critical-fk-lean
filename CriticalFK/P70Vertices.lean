import CriticalFK.P70Faces

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

def tutteRotate {n : ℕ+} (M : Decorated n) : Equiv.Perm (TutteSide M) :=
  tutteFlipPerm M * (tutteNextPerm M).symm

theorem tutteRotate_apply {n : ℕ+} (M : Decorated n) (a : TutteSide M) :
    tutteRotate M a = tutteFlip M (tutteNext M (tutteNext M a)) := rfl

def reducedRotate {n : ℕ+} (M : Decorated n) (t : Flag n) : Flag n :=
  if t.2 then (M.1.val (edgeFlip n t.1), true) else (M.1.val.symm t.1, false)

theorem reducedRotate_bit {n : ℕ+} (M : Decorated n) (t : Flag n) :
    (reducedRotate M t).2 = t.2 := by
  cases hb : t.2 <;> simp [reducedRotate, hb]

theorem tutteRotate_base {n : ℕ+} (M : Decorated n) (q : TutteTriangle M) :
    tutteRotate M (.inr q) = .inl (across M.1.val 1 (seam M (triangleFlag M q))) := by
  rw [tutteRotate_apply]
  change tutteFlip M (tutteNext M (.inl (triangleFlag M q))) = _
  rw [tutteNext_first M _ (triangleFlag_first M q)]
  rfl

theorem tutteRotate_second {n : ℕ+} (M : Decorated n) (t : Flag n)
    (ht : ¬ firstFlag M t) : tutteRotate M (.inl t) = .inl (reducedRotate M t) := by
  rw [tutteRotate_apply, tutteNext_second M t ht]
  change Sum.inl (across M.1.val 1 (triangleFlag M (triangleOf M t))) = _
  rw [triangleFlag_of_second M t ht]
  unfold firstFlag at ht
  cases hb : t.2 <;> by_cases he : t.1.1 ∈ M.2 <;>
    simp [hb, he] at ht <;>
    simp [seam, he, across_zero, across_two, across_one, reducedRotate, hb]

theorem tutteRotate_first {n : ℕ+} (M : Decorated n) (t : Flag n)
    (ht : firstFlag M t) :
    tutteRotate M (.inl t) = .inr (triangleOf M (otherSeam M t)) := by
  rw [tutteRotate_apply, tutteNext_first M t ht,
    tutteNext_second M _ (by simpa only [firstFlag_seam, not_not] using ht),
    triangleOf_seam]
  change Sum.inr (triangleOf M (otherSeam M (triangleFlag M (triangleOf M t)))) = _
  rw [triangleFlag_of_first M t ht]

theorem tutteRotate_first_twice {n : ℕ+} (M : Decorated n) (t : Flag n)
    (ht : firstFlag M t) :
    tutteRotate M (tutteRotate M (.inl t)) = .inl (reducedRotate M t) := by
  rw [tutteRotate_first M t ht, tutteRotate_base,
    triangleFlag_of_second M _ (by simpa only [firstFlag_otherSeam, not_not] using ht),
    seam_involutive]
  unfold firstFlag at ht
  cases hb : t.2 <;> by_cases he : t.1.1 ∈ M.2 <;>
    simp [hb, he] at ht <;>
    simp [otherSeam, he, across_zero, across_two, across_one, reducedRotate, hb]

def sideVertex {n : ℕ+} (M : Decorated n) : TutteSide M → Vertex M.1.val ⊕ Face M.1.val
  | .inl t => if t.2 then .inr ((vertexGraph (faceRotation M.1.val)).connectedComponentMk
      (edgeFlip n t.1)) else .inl ((vertexGraph M.1.val).connectedComponentMk t.1)
  | .inr q => if (triangleFlag M q).2 then
      .inr ((vertexGraph (faceRotation M.1.val)).connectedComponentMk (triangleFlag M q).1)
    else .inl ((vertexGraph M.1.val).connectedComponentMk (edgeFlip n (triangleFlag M q).1))

theorem component_perm_step {α : Type} (p : Equiv.Perm α) (a : α) :
    (relationGraph (fun x y => p x = y)).connectedComponentMk (p a) =
      (relationGraph (fun x y => p x = y)).connectedComponentMk a := by
  apply SimpleGraph.ConnectedComponent.eq.mpr
  by_cases h : p a = a
  · rw [h]
  · have ha : (relationGraph (fun x y => p x = y)).Adj a (p a) :=
      ⟨Ne.symm h, Or.inl rfl⟩
    exact ha.reachable.symm

theorem vertex_step {n : ℕ+} (p : Rotation n) (a : Dart n) :
    (vertexGraph p).connectedComponentMk (p a) = (vertexGraph p).connectedComponentMk a :=
  component_perm_step p a

theorem vertex_step_symm {n : ℕ+} (p : Rotation n) (a : Dart n) :
    (vertexGraph p).connectedComponentMk (p.symm a) = (vertexGraph p).connectedComponentMk a := by
  simpa using (vertex_step p (p.symm a)).symm

theorem sideVertex_reduced {n : ℕ+} (M : Decorated n) (t : Flag n) :
    sideVertex M (.inl (reducedRotate M t)) = sideVertex M (.inl t) := by
  cases hb : t.2
  · simp [sideVertex, reducedRotate, hb, vertex_step_symm]
  · simp only [reducedRotate, hb, ↓reduceIte, sideVertex]
    apply congrArg Sum.inr
    have h := vertex_step_symm (faceRotation M.1.val) (edgeFlip n t.1)
    exact h

theorem sideVertex_rotate_base {n : ℕ+} (M : Decorated n) (q : TutteTriangle M) :
    sideVertex M (tutteRotate M (.inr q)) = sideVertex M (.inr q) := by
  rw [tutteRotate_base]
  have ht := triangleFlag_first M q
  unfold firstFlag at ht
  simp only [sideVertex]
  generalize triangleFlag M q = t at *
  cases hb : t.2 <;> by_cases he : t.1.1 ∈ M.2 <;>
    simp [hb, he] at ht
  · simp [seam, he, across_zero, across_one, hb, vertex_step_symm]
  · simp only [seam, he, ↓reduceIte, across_two, across_one, hb,
      Bool.not_true, Bool.false_eq_true]
    apply congrArg Sum.inr
    have h := vertex_step_symm (faceRotation M.1.val) t.1
    exact h

theorem sideVertex_rotate {n : ℕ+} (M : Decorated n) (a : TutteSide M) :
    sideVertex M (tutteRotate M a) = sideVertex M a := by
  cases a with
  | inr q => exact sideVertex_rotate_base M q
  | inl t =>
    by_cases ht : firstFlag M t
    · have h := sideVertex_rotate_base M (triangleOf M (otherSeam M t))
      rw [← tutteRotate_first M t ht, tutteRotate_first_twice M t ht,
        sideVertex_reduced] at h
      exact h.symm
    · rw [tutteRotate_second M t ht, sideVertex_reduced]

end CriticalFK.P70

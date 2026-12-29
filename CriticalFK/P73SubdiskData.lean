import CriticalFK.P73ComponentBoundary

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {n : ℕ+}

def normalizedDecoration (T : Decorated n) (A : Finset (Edge n)) (r : retainedDarts A)
    (hc : ∀ a b, (submapGraph T.1.val A).Reachable a b) : Decorated (submapSize A r) :=
  (normalizedMap T.1 A r hc,
    Finset.univ.filter (fun i => (submapDartEquiv A r (i, false)).val.1 ∈ T.2))

theorem normalized_crossed (T : Decorated n) (A : Finset (Edge n)) (r : retainedDarts A)
    (hc : ∀ a b, (submapGraph T.1.val A).Reachable a b) (a : Dart (submapSize A r)) :
    a.1 ∈ (normalizedDecoration T A r hc).2 ↔ (submapDartEquiv A r a).val.1 ∈ T.2 := by
  rcases a with ⟨i, b⟩
  change i ∈ Finset.univ.filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases b
  · rfl
  · have he := congrArg Subtype.val (submapDartEquiv_flip A r (i, false))
    simp only [P70.edgeFlip_apply, Bool.not_false, submapFlip_apply] at he
    rw [he]

theorem normalized_coloring (T : Decorated n) (A : Finset (Edge n)) (r : retainedDarts A)
    (hc : ∀ a b, (submapGraph T.1.val A).Reachable a b) {c : Dart n → Bool}
    (hcol : IsColoring T c) : IsColoring (normalizedDecoration T A r hc)
      (fun a => c (submapDartEquiv A r a).val) := by
  constructor
  · intro a
    change c (submapDartEquiv A r (normalizedRotation T.1.val A r a)).val = _
    rw [normalizedRotation_congr T.1.val A r]
    exact (cycle_invariant T.1.val c hcol.1
      (returnPerm_cycle_step T.1.val (retainedDarts A) (submapDartEquiv A r a))).symm
  · intro a
    dsimp only
    rw [normalized_crossed, submapDartEquiv_flip, submapFlip_apply]
    exact hcol.2 _

theorem normalized_face_iff (M : PlanarMap n) (A : Finset (Edge n)) (r : retainedDarts A)
    (hc : ∀ a b, (submapGraph M.val A).Reachable a b) (a b : Dart (submapSize A r)) :
    faceOf (normalizedMap M A r hc) a = faceOf (normalizedMap M A r hc) b ↔
      ((boundaryPerm M.val A)⁻¹).SameCycle
        (submapDartEquiv A r a).val (submapDartEquiv A r b).val := by
  rw [face_eq_iff_sameCycle]
  change (faceRotation (normalizedRotation M.val A r)).SameCycle a b ↔ _
  rw [sameCycle_semiconj_iff _ _ (submapDartEquiv A r) (submapDartEquiv A r).injective
    (normalizedFace_congr M.val A r), submap_boundary_return_forward, returnPerm_sameCycle]

def normalizedFaceDartsEquiv (M : PlanarMap n) (A : Finset (Edge n)) (r : retainedDarts A)
    (hc : ∀ a b, (submapGraph M.val A).Reachable a b) (a : Dart (submapSize A r)) :
    {b : Dart (submapSize A r) // b ∈ faceDarts (normalizedMap M A r hc)
      (faceOf (normalizedMap M A r hc) a)} ≃
    {b : retainedDarts A // ((boundaryPerm M.val A)⁻¹).SameCycle
      (submapDartEquiv A r a).val b.val} :=
  (submapDartEquiv A r).subtypeEquiv (fun b => by
    simp only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [eq_comm, normalized_face_iff])

theorem normalized_face_degree (M : PlanarMap n) (A : Finset (Edge n)) (r : retainedDarts A)
    (hc : ∀ a b, (submapGraph M.val A).Reachable a b) (a : Dart (submapSize A r)) :
    faceDegree (normalizedMap M A r hc) (faceOf (normalizedMap M A r hc) a) =
      Nat.card {b : retainedDarts A // ((boundaryPerm M.val A)⁻¹).SameCycle
        (submapDartEquiv A r a).val b.val} := by
  have he := Nat.card_congr (normalizedFaceDartsEquiv M A r hc a)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, faceDegree] using he

theorem component_face_iff (M : PlanarMap n) (A : Finset (Edge n)) (r : retainedDarts A)
    (a b : Dart (submapSize (componentEdges M.val A r.val) (componentRoot M.val A r))) :
    faceOf (componentMap M A r) a = faceOf (componentMap M A r) b ↔
      ((boundaryPerm M.val A)⁻¹).SameCycle
        (submapDartEquiv _ (componentRoot M.val A r) a).val
        (submapDartEquiv _ (componentRoot M.val A r) b).val := by
  rw [face_eq_iff_sameCycle]
  change (faceRotation (normalizedRotation M.val _ _)).SameCycle a b ↔ _
  rw [sameCycle_semiconj_iff _ _ (submapDartEquiv _ (componentRoot M.val A r))
    (submapDartEquiv _ (componentRoot M.val A r)).injective
    (normalizedFace_congr M.val _ _), component_boundary_sameCycle]

#print axioms normalized_coloring
#print axioms component_face_iff
end CriticalFK.P73

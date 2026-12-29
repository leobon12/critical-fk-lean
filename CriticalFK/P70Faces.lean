import CriticalFK.P70Permutations

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

theorem reachable_invariant {α β : Type*} (G : SimpleGraph α) (f : α → β)
    (hf : ∀ a b, G.Adj a b → f a = f b) {a b : α} (h : G.Reachable a b) : f a = f b := by
  rcases h with ⟨p⟩
  induction p with
  | nil => rfl
  | cons h p ih => exact (hf _ _ h).trans ih

def sideTriangle {n : ℕ+} (M : Decorated n) : TutteSide M → TutteTriangle M
  | .inl t => triangleOf M t
  | .inr q => q

theorem sideTriangle_next {n : ℕ+} (M : Decorated n) (a : TutteSide M) :
    sideTriangle M (tutteNext M a) = sideTriangle M a := by
  cases a with
  | inl t =>
    by_cases ht : firstFlag M t
    · rw [tutteNext_first M t ht]
      exact triangleOf_seam M t
    · rw [tutteNext_second M t ht]
      rfl
  | inr q => exact triangleOf_triangleFlag M q

def tutteFaceGraph {n : ℕ+} (M : Decorated n) : SimpleGraph (TutteSide M) :=
  relationGraph (fun a b => tutteNext M a = b)

theorem tutteFace_step {n : ℕ+} (M : Decorated n) (a : TutteSide M) :
    (tutteFaceGraph M).Reachable a (tutteNext M a) := by
  apply SimpleGraph.Adj.reachable
  exact ⟨(tutteNext_ne M a).symm, Or.inl rfl⟩

theorem tutteFace_to_base {n : ℕ+} (M : Decorated n) (a : TutteSide M) :
    (tutteFaceGraph M).Reachable a (.inr (sideTriangle M a)) := by
  cases a with
  | inr q => exact .rfl
  | inl t =>
    by_cases ht : firstFlag M t
    · have h := (tutteFace_step M (.inl t)).trans (tutteFace_step M (tutteNext M (.inl t)))
      rw [tutteNext_first M t ht, tutteNext_second M _ (by
        simpa only [firstFlag_seam, not_not] using ht), triangleOf_seam] at h
      exact h
    · have h := tutteFace_step M (.inl t)
      rw [tutteNext_second M t ht] at h
      exact h

theorem tutteFace_reachable_iff {n : ℕ+} (M : Decorated n) (a b : TutteSide M) :
    (tutteFaceGraph M).Reachable a b ↔ sideTriangle M a = sideTriangle M b := by
  constructor
  · apply reachable_invariant
    intro u v h
    rcases h.2 with h | h
    · rw [← h, sideTriangle_next]
    · rw [← h, sideTriangle_next]
  · intro h
    exact (tutteFace_to_base M a).trans (h ▸ (tutteFace_to_base M b).symm)

/-- Face components are exactly the flag-pair triangles. -/
def tutteFaceEquivTriangle {n : ℕ+} (M : Decorated n) :
    (tutteFaceGraph M).ConnectedComponent ≃ TutteTriangle M where
  toFun := Quot.lift (sideTriangle M) (fun _ _ h => (tutteFace_reachable_iff M _ _).1 h)
  invFun q := (tutteFaceGraph M).connectedComponentMk (.inr q)
  left_inv q := by
    refine q.ind ?_
    intro a
    exact (SimpleGraph.ConnectedComponent.eq.mpr (tutteFace_to_base M a)).symm
  right_inv _ := rfl

theorem tutte_face_count {n : ℕ+} (M : Decorated n) :
    Nat.card (tutteFaceGraph M).ConnectedComponent = 2 * (n : ℕ) := by
  rw [Nat.card_congr (tutteFaceEquivTriangle M), Nat.card_eq_fintype_card, triangle_card]

theorem tutte_face_three_sides {n : ℕ+} (M : Decorated n) (q : TutteTriangle M) :
    (Finset.univ.filter (fun a : TutteSide M => sideTriangle M a = q)).card = 3 := by
  have he : Finset.univ.filter (fun a : TutteSide M => sideTriangle M a = q) =
      {Sum.inl (triangleFlag M q), Sum.inl (seam M (triangleFlag M q)), Sum.inr q} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    cases a with
    | inl t =>
      simp only [sideTriangle, Sum.inl.injEq, Sum.inl_ne_inr, or_false]
      calc
        triangleOf M t = q ↔ triangleOf M (triangleFlag M q) = triangleOf M t := by
          rw [triangleOf_triangleFlag, eq_comm]
        _ ↔ t = triangleFlag M q ∨ t = seam M (triangleFlag M q) := triangleOf_eq_iff _ _ _
    | inr r => simp [sideTriangle]
  rw [he]
  simp [(seam_ne M _).symm]

#print axioms tutte_face_count
#print axioms tutte_face_three_sides
end CriticalFK.P70

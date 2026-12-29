import CriticalFK.P866Affine

/-! P1801: the repaired witness of a branch. A branch is a run of common slots; the first one in the order of
the source may be the active slot at one realization and another slot at the next one. The witness is now the common slot at
the consumer position 0 if the branch has one, else the one at the source position 0, else the first one. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1801
open I01 P866

/-- The common slots of branch number r, in the order of the source. -/
def branchPairs (s t : List (ℕ × ℕ)) (rev : Bool) (r : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  match (transportValues s t rev)[r]? with
  | some v => (pairs s t).filter fun z => pairValue rev z = v
  | none => []

/-- The slot which represents branch number r. -/
def witness (s t : List (ℕ × ℕ)) (rev : Bool) (r : ℕ) : Option ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let l := branchPairs s t rev r
  (l.find? fun z => z.2.2 = 0).or ((l.find? fun z => z.1.2 = 0).or l.head?)

theorem witness_mem {s t : List (ℕ × ℕ)} {rev : Bool} {r : ℕ} {z} (h : witness s t rev r = some z) : z ∈ branchPairs s t rev r := by
  unfold witness at h
  simp only [Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h | ⟨-, h⟩⟩
  · exact List.mem_of_find?_eq_some h
  · exact List.mem_of_find?_eq_some h
  · exact List.mem_of_head? h

/-- Same text as `P866.witness_exists`. -/
theorem witness_exists {s t : List (ℕ × ℕ)} {rev : Bool} {r : ℕ} (h : r < (transportValues s t rev).length) :
    ∃ z, witness s t rev r = some z ∧ z ∈ pairs s t ∧ (transportValues s t rev)[r]? = some (pairValue rev z) := by
  have hv := List.getElem?_eq_getElem h
  have hm : (transportValues s t rev)[r] ∈ transportValues s t rev := List.getElem_mem h
  obtain ⟨y, hy, hyv⟩ : ∃ y ∈ pairs s t, pairValue rev y = (transportValues s t rev)[r] := by
    have h2 : ∀ v ∈ transportValues s t rev, ∃ y ∈ pairs s t, pairValue rev y = v := by
      intro v hv
      rw [values_eq] at hv
      simpa using hv
    exact h2 _ hm
  have hb : y ∈ branchPairs s t rev r := by
    unfold branchPairs; rw [hv]; exact List.mem_filter.2 ⟨hy, by simpa using hyv⟩
  obtain ⟨z, hz⟩ : ∃ z, witness s t rev r = some z := by
    cases hw : witness s t rev r with
    | some z => exact ⟨z, rfl⟩
    | none =>
      unfold witness at hw
      simp only [Option.or_eq_none_iff, List.head?_eq_none_iff] at hw
      rw [hw.2.2] at hb; exact (List.not_mem_nil hb).elim
  have h1 := witness_mem hz
  unfold branchPairs at h1
  rw [hv] at h1
  obtain ⟨h2, h3⟩ := List.mem_filter.1 h1
  exact ⟨z, hz, h2, by rw [hv, of_decide_eq_true h3]⟩

end CriticalFK.P1801
#print axioms CriticalFK.P1801.witness_exists

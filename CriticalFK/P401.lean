import CriticalFK.S21StatementsEnumeration

/-! `S21.EnumerationFacts`: finite combinatorics of the fixed-code enumeration
(pp. 199-202), proved without any hypothesis. -/
noncomputable section
open scoped BigOperators Classical
namespace CriticalFK.P401
open CriticalFK.S21

/-- Neighbours in a strictly increasing list have no entry of the list between them. -/
theorem zip_tail_gap : ∀ (l : List ℤ), l.Pairwise (· < ·) → ∀ p ∈ l.zip l.tail,
    p.1 < p.2 ∧ ∀ x ∈ l, ¬ (p.1 < x ∧ x < p.2)
  | [], _, p, hp => by simp at hp
  | [a], _, p, hp => by simp at hp
  | a :: b :: l, h, p, hp => by
    have h' := List.pairwise_cons.1 h
    have h'' := List.pairwise_cons.1 h'.2
    have hab : a < b := h'.1 b (by simp)
    rw [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · refine ⟨hab, fun x hx hlt => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact lt_irrefl _ hlt.1
      · exact lt_irrefl _ hlt.2
      · exact lt_asymm hlt.2 (h''.1 x hx)
    · obtain ⟨h1, h2⟩ := zip_tail_gap (b :: l) h'.2 p hp
      refine ⟨h1, fun x hx hlt => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact lt_asymm hlt.1 (h'.1 p.1 (List.of_mem_zip (a := p.1) (b := p.2) hp).1)
      · exact h2 x hx hlt

theorem fullGaps_spec {n : ℕ} (F : Leaves n) : (fullGaps F).length ≤ n ∧
    ∀ pair ∈ fullGaps F, pair.1 < pair.2 ∧
      ∀ e, ¬ (pair.1 < F.time e ∧ F.time e < pair.2) := by
  constructor
  · have h : (Finset.univ.image F.time).card ≤ n := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := F.time)
    simp only [fullGaps, List.length_zip, Finset.length_sort]
    exact (min_le_left _ _).trans h
  · intro p hp
    obtain ⟨h1, h2⟩ := zip_tail_gap _ (Finset.sortedLT_sort _).pairwise p hp
    exact ⟨h1, fun e => h2 _ ((Finset.mem_sort _).2 (Finset.mem_image_of_mem _ (Finset.mem_univ e)))⟩

theorem graph_valid {R J d m A B H budget : ℕ} (q : ExactAssignment m H budget)
    (c : AddressCode R J (d + m) A B) (a : AddressLayout d m) (s : Scales)
    (U C L : ℝ) (h : q.Valid c a s U) : (q.graph c a s U C L).Valid s.J := by
  obtain ⟨-, hJ, hc, -⟩ := h
  refine ⟨fun e => hJ ▸ (hc e).1, fun e he => ?_, fun e => ⟨?_, ?_⟩, fun e => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    simp [ExactAssignment.graph, ExactAssignment.leaves, AddressLayout.depth, hJ]
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · simp [ExactAssignment.graph, ExactAssignment.leaves, AddressLayout.depth]
  · refine Fin.addCases (fun i hi => ?_) (fun i _ => ⟨i, rfl⟩) e
    exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hi

theorem indices_card {m H budget : ℕ} (q : ExactAssignment m H budget) :
    q.indices.card ≤ m := by
  have hsub : q.indices.image some ⊆ Finset.univ.image q.forced := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨e, he⟩ := (Finset.mem_filter.1 hk).2
    exact Finset.mem_image.2 ⟨e, Finset.mem_univ e, he⟩
  rw [← Finset.card_image_of_injective _ (Option.some_injective (Fin H))]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- The statement of the skeleton, with no hypothesis. -/
theorem EnumerationFacts_of : CriticalFK.S21.EnumerationFacts := by
  refine ⟨?_, ?_, fun n F => fullGaps_spec F⟩
  · intro R J d m A B H budget q c a s U C L h
    refine ⟨graph_valid q c a s U C L h, ?_, indices_card q, ?_, ?_⟩
    · simp only [ExactAssignment.graph]
      rw [Finset.card_image_of_injective _ (Fin.castAdd_injective d m)]
      simp
    · intro k hk
      obtain ⟨e, he⟩ := (Finset.mem_filter.1 hk).2
      exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩⟩
    · intro k _ l _ hkl
      refine Finset.disjoint_left.2 fun e he he' => hkl ?_
      exact Option.some_injective _
        ((Finset.mem_filter.1 he).2.symm.trans (Finset.mem_filter.1 he').2)
  · intro R J d m A B H budget q c a s U
    simp [exactAssignments]

end CriticalFK.P401

import CriticalFK.P1827Match

/-! P1827: colours pass along chains of loops. If k separates i from j then the separators of i, k and of k, j are among the
separators of i, j other than k. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P1827
open ST3

theorem cuts_chain {K I J M : Loop} (dKI : Disjoint K.trace I.trace) (dKM : Disjoint K.trace M.trace)
    (dMI : Disjoint M.trace I.trace) (h1 : Cuts M I K) (h2 : Cuts K I J) : M.trace ≠ J.trace ∧ Cuts M I J := by
  obtain ⟨p, hp⟩ := (trace_conn I).nonempty
  have hpM : p ∈ M.traceᶜ := fun h => dMI.le_bot ⟨h, hp⟩
  set C := connectedComponentIn M.traceᶜ p with hC
  have cC : IsConnected C := isConnected_connectedComponentIn_iff.2 hpM
  have hpC : p ∈ C := mem_connectedComponentIn hpM
  -- the loop K is off the component, and off its closure
  have hKC : Disjoint C K.trace := disjoint_left.2 fun q hq hq' => h1 p hp q hq' hq
  have hcl : closure C ⊆ C ∪ M.trace := by
    intro q hq
    by_cases h : q ∈ M.trace
    · exact .inr h
    refine .inl (?_ : q ∈ connectedComponentIn M.traceᶜ p)
    refine (cC.isPreconnected.subset_closure (t := insert q C) (subset_insert _ _)
      (insert_subset hq subset_closure)).subset_connectedComponentIn (mem_insert_of_mem _ hpC) ?_ (mem_insert _ _)
    exact insert_subset h (connectedComponentIn_subset _ _)
  have hKcl : Disjoint (closure C) K.trace := disjoint_left.2 fun q hq hq' => (hcl hq).elim
    (fun h => hKC.le_bot ⟨h, hq'⟩) fun h => dKM.le_bot ⟨hq', h⟩
  have key : ∀ q ∈ closure C, q ∉ J.trace := fun q hq hq' =>
    h2 p hp q hq' (joins_of cC.isPreconnected.closure hKcl (subset_closure hpC) hq)
  refine ⟨fun e => ?_, fun p' hp' q hq hj => ?_⟩
  · -- the closure of the component meets M
    have hCo : IsOpen C := (P170.trace_isClosed M).isOpen_compl.connectedComponentIn
    have hne : ¬ IsClosed C := fun hc => by
      obtain ⟨m, hm⟩ := (trace_conn M).nonempty
      have hu : C = univ := (isClopen_iff.1 ⟨hc, hCo⟩).resolve_left cC.nonempty.ne_empty
      exact connectedComponentIn_subset _ _ (hu ▸ mem_univ m : m ∈ C) hm
    obtain ⟨q, hq, hq'⟩ : ∃ q ∈ closure C, q ∉ C := by
      by_contra hn
      push Not at hn
      exact hne (isClosed_of_closure_subset hn)
    exact key q hq (e ▸ (hcl hq).resolve_left hq')
  · have h3 : Joins M p p' := joins_of (trace_conn I).isPreconnected dMI.symm hp hp'
    refine key q (subset_closure ?_) hq
    change q ∈ connectedComponentIn M.traceᶜ p
    rw [connectedComponentIn_eq h3]; exact hj

section Induction
variable {Γ : LoopCollection}

/-- The separators of i and j. -/
def between (i j : Occurrence Γ) : Set (Occurrence Γ) :=
  {k | k ≠ i ∧ k ≠ j ∧ Cuts (occurrenceLoop k) (occurrenceLoop i) (occurrenceLoop j)}

theorem between_symm (i j : Occurrence Γ) : between i j = between j i :=
  Set.ext fun _ => ⟨fun h => ⟨h.2.1, h.1, cuts_symm h.2.2⟩, fun h => ⟨h.2.1, h.1, cuts_symm h.2.2⟩⟩

theorem between_finite (hy : Γ.IsSimpleDisjoint) (i j : Occurrence Γ) : (between i j).Finite := by
  obtain ⟨ε, hε, h⟩ := cuts_large (half_pos (lt_min (occ_pos i) (occ_pos j)))
  refine (finite_large_occurrences Γ ε hε).subset fun k hk => h _ _ _ ?_ ?_ (hy.2 _ _ hk.1.symm) (hy.2 _ _ hk.2.1.symm) hk.2.2
  · have := min_le_left (occurrenceLoop i).diameter (occurrenceLoop j).diameter; have := occ_pos i; linarith
  · have := min_le_right (occurrenceLoop i).diameter (occurrenceLoop j).diameter; have := occ_pos j; linarith

theorem between_left (hy : Γ.IsSimpleDisjoint) {i j k : Occurrence Γ} (hk : k ∈ between i j) : between i k ⊂ between i j := by
  refine ⟨fun m hm => ?_, fun h => (h hk).2.1 rfl⟩
  obtain ⟨h1, h2⟩ := cuts_chain (hy.2 k i hk.1) (hy.2 k m hm.2.1.symm) (hy.2 m i hm.1) hm.2.2 hk.2.2
  exact ⟨hm.1, fun e => h1 (by rw [e]), h2⟩

theorem between_right (hy : Γ.IsSimpleDisjoint) {i j k : Occurrence Γ} (hk : k ∈ between i j) : between k j ⊂ between i j := by
  rw [between_symm k j, between_symm i j]
  exact between_left hy (between_symm i j ▸ hk)

/-- **Chains.** A relation which holds for loops with nothing between them, and is transitive, holds for all loops. -/
theorem chain (hy : Γ.IsSimpleDisjoint) {R : Occurrence Γ → Occurrence Γ → Prop} (h0 : ∀ i, R i i)
    (h1 : ∀ i j, i ≠ j → between i j = ∅ → R i j) (h2 : ∀ i j k, R i j → R j k → R i k) (i j : Occurrence Γ) : R i j := by
  induction hn : (between i j).ncard using Nat.strong_induction_on generalizing i j with
  | _ n ih =>
    by_cases hij : i = j
    · exact hij ▸ h0 i
    rcases (between i j).eq_empty_or_nonempty with h | ⟨k, hk⟩
    · exact h1 i j hij h
    · have hf := between_finite hy i j
      exact h2 i k j (ih _ (hn ▸ ncard_lt_ncard (between_left hy hk) hf) _ _ rfl)
        (ih _ (hn ▸ ncard_lt_ncard (between_right hy hk) hf) _ _ rfl)

end Induction
end CriticalFK.P1827
#print axioms CriticalFK.P1827.chain

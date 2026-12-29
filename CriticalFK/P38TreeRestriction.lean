import CriticalFK.P38BoundarySeparation

/-! A boundary lying inside an active tree domain must belong to a strict
descendant. This rules out additional loops when restricting a nested
collection to one of its cell interiors. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace CriticalFK.P38.SeparatedDomainTree
variable {X : Type*} [TopologicalSpace X] (T : SeparatedDomainTree X)

theorem frontier_hits_domain (s t : List ℕ) (hs : T.active s) (ht : T.active t)
    (hh : (frontier (T.domain s) ∩ T.domain t).Nonempty) :
    ∃ r : List ℕ, r ≠ [] ∧ s = r ++ t := by
  induction s using List.reverseRecOn generalizing T t with
  | nil =>
    obtain ⟨x, hx, hxt⟩ := hh
    have hsub : T.domain t ⊆ T.domain [] := by
      simpa only [List.append_nil] using T.domain_suffix t [] (by simpa using ht)
    exact ((disjoint_left.1 (disjoint_frontier_iff_isOpen.2 (T.isOpen [])))
      hx (hsub hxt)).elim
  | append_singleton s i ih =>
    rcases List.eq_nil_or_concat' t with rfl | ⟨t, j, rfl⟩
    · exact ⟨s ++ [i], by simp, by simp⟩
    · by_cases hij : i = j
      · subst j
        obtain ⟨r, hr, he⟩ := ih (T.shift i) t hs ht hh
        exact ⟨r, hr, by rw [he, List.append_assoc]⟩
      · obtain ⟨x, hx, hxt⟩ := hh
        have hsi : T.active [i] := T.active_suffix s [i] hs
        have htj : T.active [j] := T.active_suffix t [j] ht
        exact ((disjoint_left.1 (T.siblings [] i j hsi htj hij))
          ((closure_mono (T.domain_suffix s [i] hs)) (frontier_subset_closure hx))
          (subset_closure ((T.domain_suffix t [j] ht) hxt))).elim

theorem frontier_subset_domain_iff (s t : List ℕ) (hs : T.active s) (ht : T.active t)
    (hn : (frontier (T.domain s)).Nonempty) :
    frontier (T.domain s) ⊆ T.domain t ↔
      ∃ r : List ℕ, r ≠ [] ∧ s = r ++ t := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hn
    exact T.frontier_hits_domain s t hs ht ⟨x, hx, h hx⟩
  · rintro ⟨r, hr, rfl⟩
    exact frontier_subset_closure.trans (T.closure_proper_suffix hr t hs)

#print axioms frontier_subset_domain_iff

end CriticalFK.P38.SeparatedDomainTree

import CriticalFK.K16Disk

/-! K16: blocks with n pieces have finitely many wirings. So the clause of the wiring in `I01.SameLocal` adds one finite factor to `P598.NumbersBounded`
(`P598.Gap1`): there `kindCode q` fixes the number of pieces. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.K16
open I01 I01.Wiring

/-- Lists of length n with entries from a finite set. -/
theorem lists_finite {α : Type*} {S : Set α} (hS : S.Finite) (n : ℕ) : {l : List α | l.length = n ∧ ∀ a ∈ l, a ∈ S}.Finite := by
  have := hS.to_subtype
  refine ((List.finite_length_eq S n).image (List.map Subtype.val)).subset ?_
  rintro l ⟨h1, h2⟩
  exact ⟨l.attachWith (· ∈ S) h2, by simpa using h1, by simp⟩

theorem ends_length (c : FiniteChartCode) (i j : ℕ) : (ends c i j).length = 16 := by simp [ends]

/-- **Finitely many wirings** for blocks with n pieces. -/
theorem wiring_finite (n : ℕ) : (blockWiring '' {q | (blockKinds q).length = n}).Finite := by
  have h1 := lists_finite (List.finite_length_eq (Bool × Bool × Bool × Bool) n) n
  have h2 := lists_finite (lists_finite (S := (univ : Set Bool)) finite_univ 16) n
  have h3 := lists_finite h2 n
  have h4 := lists_finite (lists_finite (lists_finite (S := (univ : Set Bool)) finite_univ 16) n) n
  refine (h1.finite_subsets.prod h4).subset ?_
  rintro _ ⟨q, hq, rfl⟩
  have hn : (q.1.groups.getD q.2.val []).length = n := by
    have : (blockKinds q).length = n := hq
    simpa [blockKinds] using this
  refine ⟨?_, ?_⟩
  · rintro M ⟨x, P, m, -, rfl⟩
    refine ⟨by simpa using hn, fun l hl => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
    change (List.map _ _).length = n
    simpa using hn
  · refine ⟨by simpa [blockWiring] using hn, fun l hl => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
    refine ⟨by simpa using hn, fun e he => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
    exact ⟨ends_length _ _ _, fun _ _ => mem_univ _⟩

/-- For given kinds and rows the numbers of the local types are bounded, if they are for the type without the wiring (`r`: the clauses of `I01.SameLocal`
after the wiring). `Q` is any class of blocks with n pieces. -/
theorem bounded_of {r : LocalChartType → LocalChartType → Prop} (hsymm : ∀ q q', r q q' → r q' q) (htrans : ∀ q q' q'', r q q' → r q' q'' → r q q'')
    {Q : LocalChartType → Prop} {n : ℕ} (hn : ∀ q, Q q → (blockKinds q).length = n)
    (h : ∃ s : Set LocalChartType, s.Finite ∧ ∀ q, Q q → ∃ q' ∈ s, r q q') :
    ∃ s : Set LocalChartType, s.Finite ∧ ∀ q, Q q → ∃ q' ∈ s, blockWiring q = blockWiring q' ∧ r q q' := by
  obtain ⟨s, hs, h1⟩ := h
  -- one block of Q for each class and each wiring
  let T : Set (LocalChartType × (Set (List (List (Bool × Bool × Bool × Bool))) × List (List (List Bool)))) := s ×ˢ (blockWiring '' {q | (blockKinds q).length = n})
  have hT : T.Finite := hs.prod (wiring_finite n)
  let f : LocalChartType × (Set (List (List (Bool × Bool × Bool × Bool))) × List (List (List Bool))) → LocalChartType := fun p =>
    if h : ∃ q, Q q ∧ r q p.1 ∧ blockWiring q = p.2 then h.choose else p.1
  refine ⟨f '' T, hT.image f, fun q hq => ?_⟩
  obtain ⟨q', hq', hl⟩ := h1 q hq
  have h2 : ∃ q'', Q q'' ∧ r q'' q' ∧ blockWiring q'' = blockWiring q := ⟨q, hq, hl, rfl⟩
  refine ⟨_, ⟨(q', blockWiring q), ⟨hq', ⟨q, hn q hq, rfl⟩⟩, rfl⟩, ?_⟩
  have h3 : f (q', blockWiring q) = h2.choose := dite_eq_left h2
  rw [h3]
  obtain ⟨-, h4, h5⟩ := h2.choose_spec
  exact ⟨h5.symm, htrans _ _ _ hl (hsymm _ _ h4)⟩

end CriticalFK.K16
#print axioms CriticalFK.K16.bounded_of

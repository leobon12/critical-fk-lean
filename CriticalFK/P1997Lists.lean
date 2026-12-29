import CriticalFK.P1997Defs

/-! P1997: numbering of sublists: the k-th member of a set of numbers, and the members of a smaller set. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1997
open I01 P598

/-- The k-th number in A. -/
def nth (A : ℕ → Bool) (k : ℕ) : Option ℕ := if h : ∃ j, A j = true ∧ ((List.range j).filter A).length = k then some h.choose else none

theorem filter_count (A : ℕ → Bool) (j : ℕ) : ((List.range j).filter A).length = Nat.count (fun l => A l = true) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Nat.count_succ]
    by_cases h : A j = true <;> simp [h]

theorem nth_iff {A : ℕ → Bool} {k j : ℕ} : nth A k = some j ↔ A j = true ∧ Nat.count (fun l => A l = true) j = k := by
  have one {i j : ℕ} (hi : A i = true) (hj : A j = true) (h : Nat.count (fun l => A l = true) i = Nat.count (fun l => A l = true) j) : i = j :=
    Nat.count_injective (p := fun l => A l = true) hi hj h
  unfold nth
  simp only [filter_count]
  constructor
  · intro h
    split_ifs at h with h1
    cases h; exact h1.choose_spec
  · intro h
    have h1 : ∃ j, A j = true ∧ Nat.count (fun l => A l = true) j = k := ⟨j, h⟩
    rw [dite_eq_left h1]
    exact congrArg some (one h1.choose_spec.1 h.1 (h1.choose_spec.2.trans h.2.symm))

theorem nth_of {A : ℕ → Bool} {j : ℕ} (h : A j = true) : nth A (Nat.count (fun l => A l = true) j) = some j := nth_iff.2 ⟨h, rfl⟩

theorem transmitted_eq (f : ℕ → Unit ⊕ ℝ) : transmitted f = nth fun j => onRim (f j) := rfl

theorem kept_eq (p : S12.PrimaryNode) (s : NNReal) (k : ℕ) : kept p s k = (nth (fun j => (remains p s j).isSome) k).bind (remains p s) := by
  unfold kept nth
  split_ifs <;> rfl

/-- Members of a smaller set below a member of S, counted by their numbers in S. -/
theorem count_sub {S A : ℕ → Bool} (h : ∀ j, A j = true → S j = true) {k j : ℕ} (hj : nth S k = some j) :
    Nat.count (fun l => A l = true) j = ((Finset.range k).filter fun n => ∃ l, nth S n = some l ∧ A l = true).card := by
  obtain ⟨h1, rfl⟩ := nth_iff.1 hj
  rw [Nat.count_eq_card_filter_range]
  refine Finset.card_bij (fun l _ => Nat.count (fun l => S l = true) l) (fun l hl => ?_) (fun l hl l' hl' he => ?_) fun n hn => ?_
  · obtain ⟨g1, g2⟩ := Finset.mem_filter.1 hl
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.count_strict_mono (p := fun l => S l = true) (h l g2) (Finset.mem_range.1 g1)), l, nth_of (h l g2), g2⟩
  · exact Nat.count_injective (p := fun l => S l = true) (h l (Finset.mem_filter.1 hl).2) (h l' (Finset.mem_filter.1 hl').2) he
  · obtain ⟨g1, l, g2, g3⟩ := Finset.mem_filter.1 hn
    obtain ⟨g4, rfl⟩ := nth_iff.1 g2
    refine ⟨l, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, g3⟩, rfl⟩
    by_contra h2
    exact absurd (Finset.mem_range.1 g1) (not_lt.2 (Nat.count_monotone _ (not_lt.1 h2)))

/-- **Two lists with smaller lists at the same numbers.** -/
theorem nth_same {S A S' A' : ℕ → Bool} (h : ∀ j, A j = true → S j = true) (h' : ∀ j, A' j = true → S' j = true)
    (hS : ∀ k, (nth S k).isSome = (nth S' k).isSome) (hA : ∀ k j j', nth S k = some j → nth S' k = some j' → (A j = true ↔ A' j' = true))
    {k j j' : ℕ} (hj : nth S k = some j) (hj' : nth S' k = some j') (ha : A j = true) :
    ∃ q, nth A q = some j ∧ nth A' q = some j' := by
  refine ⟨_, nth_of ha, nth_iff.2 ⟨(hA k j j' hj hj').1 ha, ?_⟩⟩
  rw [count_sub h hj, count_sub h' hj']
  congr 1
  refine Finset.filter_congr fun n _ => ?_
  constructor
  · rintro ⟨l, g1, g2⟩
    have g3 := hS n
    rw [g1] at g3
    obtain ⟨l0, g4⟩ := Option.isSome_iff_exists.1 g3
    exact ⟨l0, g4, (hA n _ _ g4 g1).2 g2⟩
  · rintro ⟨l, g1, g2⟩
    have g3 := hS n
    rw [g1] at g3
    obtain ⟨l0, g4⟩ := Option.isSome_iff_exists.1 g3.symm
    exact ⟨l0, g4, (hA n _ _ g1 g4).1 g2⟩

end CriticalFK.P1997

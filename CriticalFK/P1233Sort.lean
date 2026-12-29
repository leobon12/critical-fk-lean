import CriticalFK.P910Sort
import Mathlib.Data.Finset.Card

/-! P1233: the place of an entry in a list which is sorted by decreasing keys. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1233
open List P910

variable {α : Type*}

theorem place_iff (key : α → ℕ) (t : ℕ) : ∀ (s : List α), s.Pairwise (fun a b => key b ≤ key a) → ∀ (j : ℕ) (x : α), s[j]? = some x →
    (t < key x ↔ j < s.countP fun a => decide (t < key a))
  | [], _, j, x, h => by simp at h
  | a :: s, hs, j, x, h => by
    obtain ⟨h1, h2⟩ := pairwise_cons.1 hs
    by_cases ha : t < key a
    · rw [countP_cons_of_pos (by simpa using ha)]
      cases j with
      | zero => obtain rfl : a = x := by simpa using h
                simp [ha]
      | succ j => rw [place_iff key t s h2 j x (by simpa using h)]; omega
    · have h0 : (a :: s).countP (fun a => decide (t < key a)) = 0 := by
        rw [countP_eq_zero]
        intro b hb
        rcases mem_cons.1 hb with rfl | hb
        · simpa using ha
        · have := h1 b hb
          simp only [decide_eq_true_eq]; omega
      rw [h0]
      have : key x ≤ key a := by
        rcases mem_cons.1 (mem_of_getElem? h) with rfl | hb
        · exact le_rfl
        · exact h1 x hb
      omega

theorem countP_index (p : α → Bool) (l : List α) (A : Finset ℕ) (hA : ∀ j, j ∈ A ↔ ∃ x, l[j]? = some x ∧ p x = true) :
    l.countP p = A.card := by
  induction l using List.reverseRecOn generalizing A with
  | nil =>
    have : A = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => by simpa using (hA j).1 hj
    simp [this]
  | append_singleton l a ih =>
    have hlt : ∀ j x, l[j]? = some x → j < l.length := fun j x h => (List.getElem?_eq_some_iff.1 h).1
    rw [countP_append, ih (A.filter (· < l.length)) fun j => by
      rw [Finset.mem_filter, hA]
      constructor
      · rintro ⟨⟨x, h1, h2⟩, h3⟩
        exact ⟨x, by rwa [getElem?_append_left h3] at h1, h2⟩
      · rintro ⟨x, h1, h2⟩
        exact ⟨⟨x, by rwa [getElem?_append_left (hlt j x h1)], h2⟩, hlt j x h1⟩]
    have hend : ∀ j ∈ A, ¬ j < l.length → j = l.length ∧ p a = true := by
      intro j hj hn
      obtain ⟨x, h1, h2⟩ := (hA j).1 hj
      have h3 := (List.getElem?_eq_some_iff.1 h1).1
      simp only [length_append, length_singleton] at h3
      have h4 : j = l.length := by omega
      subst h4
      simp only [getElem?_concat_length, Option.some.injEq] at h1
      exact ⟨rfl, h1 ▸ h2⟩
    by_cases hp : p a = true
    · have hm : l.length ∈ A := (hA _).2 ⟨a, by simp, hp⟩
      have : A = insert l.length (A.filter (· < l.length)) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_filter]
        constructor
        · intro hj
          by_cases h : j < l.length
          · exact .inr ⟨hj, h⟩
          · exact .inl (hend j hj h).1
        · rintro (rfl | h)
          · exact hm
          · exact h.1
      conv_rhs => rw [this, Finset.card_insert_of_notMem (by simp)]
      simp [hp]
    · have : A.filter (· < l.length) = A := Finset.filter_true_of_mem fun j hj => by
        by_contra h; exact hp (hend j hj h).2
      rw [this]; simp [hp]

/-- If exactly the entries at the places `A` are larger than the entry `e`, and no other entry has its key, then `e` is sorted to the place `card A`. -/
theorem sorted_place (key : α → ℕ) (l : List α) {e : ℕ} {c : α} (he : l[e]? = some c) (A : Finset ℕ)
    (h1 : ∀ j ∈ A, ∃ x, l[j]? = some x ∧ key c < key x) (h2 : ∀ j x, l[j]? = some x → j ≠ e → key c ≤ key x → j ∈ A) :
    (l.mergeSort (down key))[A.card]? = some c := by
  have hs := sorted_down key l
  have hperm := mergeSort_perm l (down key)
  set s := l.mergeSort (down key)
  have hA : s.countP (fun a => decide (key c < key a)) = A.card := by
    rw [hperm.countP_eq]
    refine countP_index _ l A fun j => ⟨fun hj => ?_, fun ⟨x, h3, h4⟩ => ?_⟩
    · obtain ⟨x, h3, h4⟩ := h1 j hj; exact ⟨x, h3, by simpa using h4⟩
    · have h4' : key c < key x := by simpa using h4
      refine h2 j x h3 ?_ h4'.le
      rintro rfl
      rw [he] at h3
      obtain rfl := Option.some.inj h3
      exact lt_irrefl _ h4'
  -- the place is inside of the list
  obtain ⟨i, hi⟩ := getElem?_of_mem (hperm.mem_iff.2 (mem_of_getElem? he))
  have hle : A.card ≤ i := by
    have := (place_iff key (key c) s hs i c hi).not.1 (lt_irrefl _)
    omega
  have hlt : A.card < s.length := hle.trans_lt (List.getElem?_eq_some_iff.1 hi).1
  have hx := getElem?_eq_getElem hlt
  set x := s[A.card]
  have h3 : key x ≤ key c := by
    have := (place_iff key (key c) s hs _ x hx).not.2 (by rw [hA]; exact lt_irrefl _)
    omega
  have h4 : key c ≤ key x := by
    rcases hle.eq_or_lt with h | h
    · rw [h, hi] at hx; rw [Option.some.inj hx]
    · obtain ⟨hi', he'⟩ := List.getElem?_eq_some_iff.1 hi
      have := pairwise_iff_getElem.1 hs A.card i hlt hi' h
      rwa [he'] at this
  obtain ⟨j, hj⟩ := getElem?_of_mem (hperm.mem_iff.1 (mem_of_getElem? hx))
  by_cases hje : j = e
  · rw [hje, he] at hj; rw [hx, ← hj]
  · obtain ⟨y, h5, h6⟩ := h1 j (h2 j x hj hje h4)
    rw [hj] at h5
    obtain rfl := Option.some.inj h5
    omega

end CriticalFK.P1233
#print axioms CriticalFK.P1233.sorted_place

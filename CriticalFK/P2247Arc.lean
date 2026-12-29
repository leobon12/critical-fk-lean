import CriticalFK.P2128Face
import CriticalFK.P2128Piece

/-! P2247, lists and numbers. A slice of a ring is an arc [s,e) of the letters 0..N-1 of its loop; the place n shows the letter s + turn h n, where h > 0 only for the slice of the central ring which begins at
the marked link (its first outer letter stands in front). `next_iff`: the letter after a place, in numbers which are the same in two scenes. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2247
open I01 S03 P1856 P2051 P2128

/-- The order of the letters of a slice: the letter number h first. -/
def turn (h n : ℕ) : ℕ := if n = 0 then h else if n ≤ h then n - 1 else n

theorem turn_lt {h n l : ℕ} (hn : n < l) (hh : h < l) : turn h n < l := by unfold turn; split_ifs <;> omega
theorem turn_zero (n : ℕ) : turn 0 n = n := by unfold turn; split_ifs <;> omega

variable {N : ℕ}

/-- An arc in the order of the ring. -/
theorem arc_list {P : Fin N → Prop} [DecidablePred P] {s e : ℕ} (he : e ≤ N) (hP : ∀ i : Fin N, P i ↔ s ≤ i.val ∧ i.val < e) (n : ℕ) (j : Fin N) :
    ((List.finRange N).filter fun i => P i)[n]? = some j ↔ n < e - s ∧ j.val = s + n := by
  have h1 : ((List.finRange N).filter fun i => P i) = List.ofFn fun i : Fin (e - s) => (⟨s + i.val, by omega⟩ : Fin N) := by
    refine sorted_eq ((List.pairwise_lt_finRange _).filter _) ?_ fun i => ?_
    · rw [List.pairwise_ofFn]
      intro a b hab
      have : a.val < b.val := hab
      exact Fin.lt_def.2 (by dsimp only; omega)
    · rw [List.mem_ofFn]
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, hP]
      constructor
      · intro h; exact ⟨⟨i.val - s, by omega⟩, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨a, rfl⟩; dsimp only; omega
  rw [h1, List.getElem?_ofFn]
  split_ifs with h
  · rw [Option.some.injEq, Fin.ext_iff]; dsimp only; omega
  · simp [h]

/-- One element moved to the front. -/
theorem front_list {α : Type} {I : List α} (hI : I.Nodup) {q : α → Prop} [DecidablePred q] {h : ℕ} {c : α} (hc : I[h]? = some c) (hq : ∀ a ∈ I, q a ↔ a = c) (n : ℕ) (hn : n < I.length) :
    (I.filter (fun i => q i) ++ I.filter fun i => ¬ q i)[n]? = I[turn h n]? := by
  obtain ⟨hl, h1⟩ := List.getElem?_eq_some_iff.1 hc
  have hcm : c ∈ I := h1 ▸ List.getElem_mem hl
  obtain ⟨A, B, hAB, hA⟩ : ∃ A B, I = A ++ c :: B ∧ A.length = h :=
    ⟨I.take h, I.drop (h+1), by rw [← h1, ← List.drop_eq_getElem_cons, List.take_append_drop], by simp; omega⟩
  have hnd := hI
  rw [hAB, List.nodup_append] at hnd
  obtain ⟨-, n2, n3⟩ := hnd
  have hA' : ∀ i ∈ A, ¬ q i := fun i hi qi => n3 i hi c (by simp) ((hq i (by rw [hAB]; simp [hi])).1 qi)
  have hB' : ∀ i ∈ B, ¬ q i := fun i hi qi => by
    have := (hq i (by rw [hAB]; simp [hi])).1 qi
    subst this; exact (List.nodup_cons.1 n2).1 hi
  have qc : q c := (hq c hcm).2 rfl
  have e : I.filter (fun i => q i) ++ I.filter (fun i => ¬ q i) = c :: (A ++ B) := by
    rw [hAB, List.filter_append, List.filter_append, List.filter_cons_of_pos (by simpa using qc), List.filter_cons_of_neg (by simpa using qc), List.filter_eq_nil_iff.2 (by simpa using hA'),
      List.filter_eq_nil_iff.2 (by simpa using hB'), List.filter_eq_self.2 (by simpa using hA'), List.filter_eq_self.2 (by simpa using hB')]
    rfl
  rw [e]
  unfold turn
  split_ifs with h2 h3
  · subst h2; rw [hc]; rfl
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h2
    rw [List.getElem?_cons_succ, hAB, List.getElem?_append_left (by omega), List.getElem?_append_left (by omega), Nat.succ_sub_one]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h2
    rw [List.getElem?_cons_succ, hAB, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), show m.succ - A.length = (m - A.length) + 1 by omega, List.getElem?_cons_succ]

/-- **The letter after a place.** -/
theorem next_iff {s e h s' e' h' n m : ℕ} {j : Fin N} {same : Prop} (h1 : s < e) (h2 : e ≤ N) (h3 : s' < e') (h4 : e' ≤ N) (g : h < e - s) (g' : h' < e' - s')
    (hs : same → s = s' ∧ e = e' ∧ h = h') (hn : ¬ same → e ≤ s' ∨ e' ≤ s) (a1 : n < e - s) (a2 : m < e' - s') (hj : j.val = s + turn h n) :
    (cyclicNext j).val = s' + turn h' m ↔ (turn h n + 1 < e - s ∧ same ∧ turn h' m = turn h n + 1) ∨ (turn h n + 1 = e - s ∧ turn h' m = 0 ∧ (s' = e ∨ (e = N ∧ s' = 0))) := by
  have k1 := turn_lt a1 g
  have k2 := turn_lt a2 g'
  have hv : (cyclicNext j).val = if j.val + 1 = N then 0 else j.val + 1 := by
    change (j.val + 1) % N = _
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hv]
  generalize turn h n = x at *
  generalize turn h' m = y at *
  by_cases hh : same
  · obtain ⟨rfl, rfl, rfl⟩ := hs hh
    simp only [hh, true_and]
    split_ifs <;> omega
  · have := hn hh
    simp only [hh, false_and, and_false, false_or]
    split_ifs <;> omega

/-- The bounds of the classes of a monotone numbering. -/
theorem bounds_up {f : Fin N → ℕ} (hf : ∀ i j, i ≤ j → f i ≤ f j) (x : ℕ) : ∃ r ≤ N, ∀ i, f i < x ↔ i.val < r := by
  classical
  by_cases h : ∃ r, ∃ hr : r < N, x ≤ f ⟨r, hr⟩
  · obtain ⟨hr, h1⟩ := Nat.find_spec h
    refine ⟨Nat.find h, hr.le, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · by_contra h2
      have := hf ⟨Nat.find h, hr⟩ i (Fin.le_def.2 (not_lt.1 h2)); omega
    · by_contra h2
      exact Nat.find_min h hi ⟨i.isLt, not_lt.1 h2⟩
  · push Not at h
    exact ⟨N, le_rfl, fun i => iff_of_true (h i.val i.isLt) i.isLt⟩

theorem bounds_down {f : Fin N → ℕ} (hf : ∀ i j, i ≤ j → f j ≤ f i) (x : ℕ) : ∃ r ≤ N, ∀ i, f i < x ↔ r ≤ i.val := by
  classical
  by_cases h : ∃ r, ∃ hr : r < N, f ⟨r, hr⟩ < x
  · obtain ⟨hr, h1⟩ := Nat.find_spec h
    refine ⟨Nat.find h, hr.le, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · exact Nat.find_min' h ⟨i.isLt, hi⟩
    · exact (hf ⟨Nat.find h, hr⟩ i (Fin.le_def.2 hi)).trans_lt h1
  · push Not at h
    exact ⟨N, le_rfl, fun i => iff_of_false (not_lt.2 (h i.val i.isLt)) (by omega)⟩

/-- The bounds in one function, strictly increasing if no class is empty. -/
theorem bounds {f : Fin N → ℕ} {L : ℕ} (hL : ∀ i, f i < L) (hs : ∀ k < L, ∃ i, f i = k) {rev : Bool} (hf : ∀ i j, i ≤ j → if rev then f j ≤ f i else f i ≤ f j) :
    ∃ r : ℕ → ℕ, (∀ x, r x ≤ N) ∧ (∀ x i, f i < x ↔ if rev then N - r x ≤ i.val else i.val < r x) ∧ r 0 = 0 ∧ r L = N ∧ ∀ x y, x < y → y ≤ L → r x < r y := by
  cases rev with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hf ⊢
    choose r h1 h2 using bounds_up hf
    refine ⟨r, h1, h2, ?_, ?_, fun x y hxy hy => ?_⟩
    · by_contra h
      have := (h2 0 ⟨0, by have := h1 0; omega⟩).2 (Nat.pos_of_ne_zero h); omega
    · by_contra h
      have := (h2 L ⟨r L, by have := h1 L; omega⟩).1 (hL _); simp at this
    · obtain ⟨i, hi⟩ := hs x (by omega)
      have a1 := (h2 y i).1 (by omega)
      have a2 := (h2 x i).not.1 (by omega)
      omega
  | true =>
    simp only [ite_true] at hf ⊢
    choose r h1 h2 using bounds_down hf
    refine ⟨fun x => N - r x, fun x => Nat.sub_le _ _, fun x i => by rw [h2]; have := h1 x; dsimp only; omega, ?_, ?_, fun x y hxy hy => ?_⟩
    · by_contra h
      dsimp only at h
      have := (h2 0 ⟨r 0, by omega⟩).2 le_rfl; omega
    · by_contra h
      dsimp only at h
      have h4 := h1 L
      have h3 : 0 < N := by omega
      have := (h2 L ⟨0, h3⟩).1 (hL _); dsimp only at this; omega
    · obtain ⟨i, hi⟩ := hs x (by omega)
      have a1 := (h2 y i).1 (by omega)
      have a2 := (h2 x i).not.1 (by omega)
      have := h1 x; dsimp only; omega
end CriticalFK.P2247

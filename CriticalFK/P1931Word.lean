import CriticalFK.P1488Defs

/-! P1931: positions in the word of a ring whose runs `l` are listed in the order of the outer corners. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1931
open I01 P490 P1488

/-- The word of the runs `l`. -/
def wd (l : List ℕ) : List Bool := (l.map fun r => true :: List.replicate r false).flatten

/-- Inner bases before the outer corner `m`. -/
def pre (l : List ℕ) (m : ℕ) : ℕ := (l.take m).sum

theorem wd_cons (r : ℕ) (l : List ℕ) : wd (r :: l) = (true :: List.replicate r false) ++ wd l := by simp [wd]

theorem basePos_zero (l : List ℕ) : basePos l 0 = 0 := by simp [basePos]
theorem basePos_cons (r : ℕ) (l : List ℕ) (m : ℕ) : basePos (r :: l) (m+1) = r + 1 + basePos l m := by
  simp only [basePos, List.take_succ_cons, List.sum_cons, List.length_cons, Nat.add_min_add_right]; omega
theorem pre_zero (l : List ℕ) : pre l 0 = 0 := by simp [pre]
theorem pre_cons (r : ℕ) (l : List ℕ) (m : ℕ) : pre (r :: l) (m+1) = r + pre l m := by simp [pre]

theorem basePos_eq {l : List ℕ} {m : ℕ} (h : m ≤ l.length) : basePos l m = pre l m + m := by
  unfold basePos pre; rw [min_eq_left h]

theorem pre_succ {l : List ℕ} {m : ℕ} (h : m < l.length) : pre l (m+1) = pre l m + l[m] := by
  unfold pre; rw [List.take_add_one, List.getElem?_eq_getElem h, List.sum_append]; simp

theorem pre_mono (l : List ℕ) {a b : ℕ} (h : a ≤ b) : pre l a ≤ pre l b := by
  unfold pre
  have : (l.take a) <+: (l.take b) := List.take_prefix_take_left h
  exact this.sublist.sum_le_sum fun _ _ => Nat.zero_le _

theorem pre_le (l : List ℕ) (m : ℕ) : pre l m ≤ l.sum := by
  unfold pre
  exact (List.take_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _

theorem pre_all (l : List ℕ) {m : ℕ} (h : l.length ≤ m) : pre l m = l.sum := by unfold pre; rw [List.take_of_length_le h]

theorem basePos_mono (l : List ℕ) {a b : ℕ} (h : a ≤ b) : basePos l a ≤ basePos l b :=
  Nat.add_le_add (pre_mono l h) (min_le_min_right _ h)

theorem basePos_lt {l : List ℕ} {a b : ℕ} (h : a < b) (ha : a < l.length) : basePos l a < basePos l b := by
  have h1 := basePos_mono l (show a+1 ≤ b from h)
  rw [basePos_eq (show a + 1 ≤ l.length from ha), pre_succ ha] at h1
  rw [basePos_eq ha.le]; omega

theorem ct_append (u v : List Bool) (b : Bool) (m : ℕ) : ct (u ++ v) b m = ct u b m + ct v b (m - u.length) := by
  unfold ct; rw [List.take_append, List.filter_append, List.length_append]

theorem ct_block_true (r m : ℕ) : ct (true :: List.replicate r false) true m = min m 1 ∧
    ct (true :: List.replicate r false) false m = min (m-1) r := by
  cases m with
  | zero => simp [ct]
  | succ m => simp [ct, List.take_replicate]

theorem wd_length (l : List ℕ) : (wd l).length = l.sum + l.length := by
  induction l with
  | nil => simp [wd]
  | cons r l ih => rw [wd_cons, List.length_append, ih]; simp; omega

theorem basePos_all (l : List ℕ) {m : ℕ} (h : l.length ≤ m) : basePos l m = (wd l).length := by
  rw [wd_length]; unfold basePos; rw [List.take_of_length_le h, min_eq_right h]

/-- Outer base `m`. -/
theorem at_base (l : List ℕ) : ∀ m < l.length, (wd l)[basePos l m]? = some true ∧ ct (wd l) true (basePos l m) = m ∧
    ct (wd l) false (basePos l m) = pre l m := by
  induction l with
  | nil => intro m h; simp at h
  | cons r l ih =>
    intro m h
    rw [wd_cons]
    cases m with
    | zero => rw [basePos_zero]; simp [ct, pre_zero]
    | succ m =>
      obtain ⟨h1, h2, h3⟩ := ih m (by simpa using h)
      have hl : (true :: List.replicate r false).length = r + 1 := by simp
      rw [basePos_cons, pre_cons, ct_append, ct_append, hl, Nat.add_sub_cancel_left, (ct_block_true r _).1, (ct_block_true r _).2, h2, h3,
        List.getElem?_append_right (by simp), hl, Nat.add_sub_cancel_left]
      exact ⟨h1, by omega, by omega⟩

/-- Inner base `t` at corner `m`. -/
theorem at_run (l : List ℕ) : ∀ m (h : m < l.length), ∀ t < l[m], (wd l)[basePos l m + 1 + t]? = some false ∧
    ct (wd l) true (basePos l m + 1 + t) = m + 1 ∧ ct (wd l) false (basePos l m + 1 + t) = pre l m + t := by
  induction l with
  | nil => intro m h; simp at h
  | cons r l ih =>
    intro m h t ht
    rw [wd_cons]
    have hl : (true :: List.replicate r false).length = r + 1 := by simp
    cases m with
    | zero =>
      simp only [List.getElem_cons_zero] at ht
      rw [basePos_zero, pre_zero, ct_append, ct_append, (ct_block_true r _).1, (ct_block_true r _).2, hl,
        List.getElem?_append_left (by simp; omega), show 0 + 1 + t - (r+1) = 0 by omega, P490.ct_zero, P490.ct_zero]
      refine ⟨?_, by omega, by omega⟩
      rw [show 0 + 1 + t = t + 1 by omega, List.getElem?_cons_succ, List.getElem?_replicate, ite_eq_left ht]
    | succ m =>
      simp only [List.getElem_cons_succ] at ht
      obtain ⟨h1, h2, h3⟩ := ih m (by simpa using h) t ht
      rw [basePos_cons, pre_cons, show r + 1 + basePos l m + 1 + t = r + 1 + (basePos l m + 1 + t) by omega, ct_append, ct_append, hl,
        Nat.add_sub_cancel_left, (ct_block_true r _).1, (ct_block_true r _).2, h2, h3, List.getElem?_append_right (by rw [hl]; omega), hl, Nat.add_sub_cancel_left]
      exact ⟨h1, by omega, by omega⟩

/-- Every position is an outer or an inner base. -/
theorem pos_cases (l : List ℕ) {i : ℕ} (hi : i < (wd l).length) : ∃ m, ∃ h : m < l.length, i = basePos l m ∨ ∃ t < l[m], i = basePos l m + 1 + t := by
  have h1 : ∃ m, i < basePos l (m+1) := ⟨l.length, by rwa [basePos_all l (Nat.le_succ _)]⟩
  obtain ⟨h2, h3⟩ := Nat.find_spec h1, fun k => Nat.find_min h1 (m := k)
  generalize Nat.find h1 = m at h2 h3
  have h4 : basePos l m ≤ i := by
    cases m with
    | zero => rw [basePos_zero]; exact Nat.zero_le _
    | succ m => exact not_lt.1 (h3 m (Nat.lt_succ_self m))
  have h5 : m < l.length := by
    by_contra h
    rw [basePos_all l (not_lt.1 h)] at h4; omega
  refine ⟨m, h5, ?_⟩
  rw [basePos_eq (show m + 1 ≤ l.length from h5), pre_succ h5] at h2
  have h6 := basePos_eq h5.le
  rcases h4.eq_or_lt with h | h
  · exact .inl h.symm
  · exact .inr ⟨i - basePos l m - 1, by omega, by omega⟩

end CriticalFK.P1931

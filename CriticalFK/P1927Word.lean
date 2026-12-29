import CriticalFK.P1488Names
import CriticalFK.P490Ring

/-! P1927: the places of the outer bases in the word of a ring. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 P490 P1488

/-- The word of a list of runs. -/
def wordOf (l : List ℕ) : List Bool := (l.map fun r => true :: List.replicate r false).flatten

theorem wordOf_cons (x : ℕ) (l : List ℕ) : wordOf (x :: l) = (true :: List.replicate x false) ++ wordOf l := rfl

theorem basePos_zero (l : List ℕ) : basePos l 0 = 0 := by simp [basePos]
theorem basePos_cons (x : ℕ) (l : List ℕ) (m : ℕ) : basePos (x :: l) (m+1) = x + 1 + basePos l m := by
  simp only [basePos, List.take_succ_cons, List.sum_cons, List.length_cons]; omega

theorem ct_append (u v : List Bool) (b : Bool) (k : ℕ) : ct (u ++ v) b (u.length + k) = ct u b u.length + ct v b k := by
  have h : List.take (u.length + k) u = u := List.take_of_length_le (by omega)
  simp [ct, List.take_append, h]

theorem base_word : ∀ (l : List ℕ) (m : ℕ), m < l.length → ∃ h : basePos l m < (wordOf l).length,
    (wordOf l)[basePos l m] = true ∧ ct (wordOf l) true (basePos l m) = m := by
  intro l
  induction l with
  | nil => intro m h; simp at h
  | cons x l ih =>
    intro m hm
    cases m with
    | zero =>
      simp only [basePos_zero]
      exact ⟨by simp [wordOf_cons], by simp [wordOf_cons], by simp [ct]⟩
    | succ m =>
      obtain ⟨h1, h2, h3⟩ := ih m (by simpa using hm)
      have hl : (true :: List.replicate x false).length = x + 1 := by simp
      simp only [basePos_cons]
      refine ⟨by rw [wordOf_cons, List.length_append, hl]; omega, ?_, ?_⟩
      · simp only [wordOf_cons]
        rw [List.getElem_append_right (by rw [hl]; omega)]
        simp only [hl, Nat.add_sub_cancel_left]; exact h2
      · rw [wordOf_cons]
        have := ct_append (true :: List.replicate x false) (wordOf l) true (basePos l m)
        rw [hl] at this
        rw [this, h3]
        have : ct (true :: List.replicate x false) true (x+1) = 1 := by
          simp [ct, List.take_of_length_le]
        omega

/-- The true letter with `m` true letters before it stands at place `m`. -/
theorem base_place {l : List ℕ} {i : ℕ} (hi : i < (wordOf l).length) (h : (wordOf l)[i] = true) (hm : ct (wordOf l) true i < l.length) :
    i = basePos l (ct (wordOf l) true i) := by
  obtain ⟨h1, h2, h3⟩ := base_word l _ hm
  have key : ∀ {i j : ℕ} (hi : i < (wordOf l).length), (wordOf l)[i] = true → i < j → ct (wordOf l) true i < ct (wordOf l) true j := by
    intro i j hi h hij
    have h4 := ct_succ (w := wordOf l) true ⟨i, hi⟩
    have h5 := ct_mono (wordOf l) true (show i + 1 ≤ j from hij)
    simp only [Fin.getElem_fin, h, ite_true] at h4
    omega
  rcases Nat.lt_trichotomy i (basePos l (ct (wordOf l) true i)) with g | g | g
  · have := key hi h g; omega
  · exact g
  · have := key h1 h2 g; omega

theorem basePos_lt {l : List ℕ} {m m' : ℕ} (h : m < m') (hm : m < l.length) : basePos l m < basePos l m' := by
  have := take_sum l m (m'-m)
  rw [show m + (m'-m) = m' by omega] at this
  rw [this]
  have h2 : 0 < ((l.drop m).take (m'-m)).length := by rw [List.length_take, List.length_drop]; omega
  omega

theorem basePos_le {l : List ℕ} {m m' : ℕ} (h : m ≤ m') : basePos l m ≤ basePos l m' := by
  have := take_sum l m (m'-m)
  rw [show m + (m'-m) = m' by omega] at this
  omega

/-- Equal chunks have equal places. -/
theorem chunk_place {l l' : List ℕ} {c c' N j : ℕ} (h : (l.drop c).take N = (l'.drop c').take N) (hj : j ≤ N) :
    basePos l (c+j) - basePos l c = basePos l' (c'+j) - basePos l' c' := by
  have h1 : (l.drop c).take j = (l'.drop c').take j := by
    have := congrArg (List.take j) h
    rwa [List.take_take, List.take_take, min_eq_left hj] at this
  rw [take_sum, take_sum, h1]; omega

theorem runWord_left (runs : List ℕ) : runWord .left runs = wordOf runs := rfl
theorem runWord_right (runs : List ℕ) : runWord .right runs = wordOf runs.reverse := by
  unfold runWord wordOf; rw [ite_eq_right (by decide)]

end CriticalFK.P1927

import CriticalFK.P491RingPerimeters
import CriticalFK.S08DefsLaws

/-! Uniform control of the two letter ranks along a ring word. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491.Rank
open I01 F14

/-- The number of bases of the colour `b` before `k`. -/
def ct (w : List Bool) (b : Bool) (k : ℕ) : ℕ := ((w.take k).filter (fun c => c == b)).length

theorem ct_zero (w : List Bool) (b : Bool) : ct w b 0 = 0 := by simp [ct]

theorem ct_succ {w : List Bool} (b : Bool) (i : Fin w.length) :
    ct w b (i.val + 1) = ct w b i.val + if w[i] = b then 1 else 0 := by
  unfold ct
  have : w.take (i.val + 1) = w.take i.val ++ [w[i.val]] := by simp
  rw [this, List.filter_append, List.length_append]
  congr 1
  change _ = if w[i.val] = b then 1 else 0
  cases w[i.val] <;> cases b <;> rfl

theorem ct_mono (w : List Bool) (b : Bool) {i j : ℕ} (h : i ≤ j) : ct w b i ≤ ct w b j :=
  (List.Sublist.filter _ (List.take_sublist_take_left h)).length_le

def word (l : List ℕ) : List Bool := (l.map fun r => true :: List.replicate r false).flatten
def ord (s : F14.Side) (runs : List ℕ) : List ℕ := if s = .left then runs else runs.reverse

theorem word_true (l : List ℕ) : ((word l).filter (fun c => c == true)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : word (a :: l) = true :: (List.replicate a false ++ word l) := by simp [word]
    rw [this]; simp only [beq_true] at ih; simp [List.filter_append, ih]

theorem word_false (l : List ℕ) : ((word l).filter (fun c => c == false)).length = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : word (a :: l) = true :: (List.replicate a false ++ word l) := by simp [word]
    rw [this]; simp only [beq_false] at ih; simp [List.filter_append, ih]

theorem run_true (s : F14.Side) (runs : List ℕ) :
    ct (runWord s runs) true (runWord s runs).length = runs.length := by
  unfold ct; rw [List.take_length]
  refine (word_true (ord s runs)).trans ?_
  unfold ord; split_ifs <;> simp

theorem run_false (s : F14.Side) (runs : List ℕ) :
    ct (runWord s runs) false (runWord s runs).length = runs.sum := by
  unfold ct; rw [List.take_length]
  refine (word_false (ord s runs)).trans ?_
  unfold ord; split_ifs <;> simp

theorem ct_append (u v : List Bool) (b : Bool) (m : ℕ) : ct (u ++ v) b m = ct u b m + ct v b (m - u.length) := by
  unfold ct; rw [List.take_append, List.filter_append, List.length_append]

theorem word_cons (a : ℕ) (l : List ℕ) : word (a :: l) = (true :: List.replicate a false) ++ word l := by simp [word]

theorem ct_block (a m : ℕ) : ct (true :: List.replicate a false) true m = min m 1 ∧
    ct (true :: List.replicate a false) false m = min (m - 1) a := by
  unfold ct
  cases m with
  | zero => simp
  | succ m =>
    rw [List.take_succ_cons, List.take_replicate]
    simp

theorem word_sums (l : List ℕ) : ∀ m ≤ (word l).length, (l.take (ct (word l) true m - 1)).sum ≤ ct (word l) false m ∧
    ct (word l) false m ≤ (l.take (ct (word l) true m)).sum := by
  induction l with
  | nil => intro m _; simp [word, ct]
  | cons a l ih =>
    intro m hm
    rw [word_cons, ct_append, ct_append, (ct_block a m).1, (ct_block a m).2]
    have hl : (true :: List.replicate a false).length = a + 1 := by simp
    rw [word_cons, List.length_append, hl] at hm
    rw [hl]
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simp [ct_zero]
    rw [show min m 1 = 1 by omega]
    rcases Nat.lt_or_ge (a + 1) m with h1 | h1
    · obtain ⟨i1, i2⟩ := ih (m - (a + 1)) (by omega)
      have h2 : 1 ≤ ct (word l) true (m - (a + 1)) := by
        cases l with
        | nil => simp [word] at hm; omega
        | cons a' l =>
          rw [word_cons, ct_append, (ct_block a' _).1]; omega
      rw [show min (m - 1) a = a by omega]
      obtain ⟨k, hk⟩ : ∃ k, ct (word l) true (m - (a + 1)) = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h2).symm⟩
      rw [hk] at i1 i2 ⊢
      rw [show 1 + (k + 1) - 1 = k + 1 by omega, show 1 + (k + 1) = (k + 1) + 1 by omega, List.take_succ_cons, List.take_succ_cons,
        List.sum_cons, List.sum_cons]
      simp only [Nat.add_sub_cancel] at i1
      omega
    · rw [show m - (a + 1) = 0 by omega, ct_zero, ct_zero]
      simp

theorem ord_length (t : Side) (runs : List ℕ) : (ord t runs).length = runs.length := by unfold ord; split_ifs <;> simp

theorem ord_sums {runs : List ℕ} {ε : ℝ} (hd : ¬ S08.RingDiscrepancy runs ε) (t : Side) {i : ℕ} (hi : i ≤ runs.length) :
    |(((ord t runs).take i).sum : ℝ) / runs.length - (i : ℝ) / runs.length| ≤ 2 * ε := by
  have h : ∀ i ≤ runs.length, |((runs.take i).sum : ℝ) / runs.length - (i : ℝ) / runs.length| ≤ ε := fun i hi => by
    by_contra hlt
    exact hd ⟨i, hi, not_le.1 hlt⟩
  have h0 : 0 ≤ ε := (abs_nonneg _).trans (h 0 (Nat.zero_le _))
  unfold ord
  split_ifs
  · linarith [h i hi]
  · have e : (((runs.reverse).take i).sum : ℝ) = (runs.take runs.length).sum - (runs.take (runs.length - i)).sum := by
      rw [List.take_reverse, List.sum_reverse, List.take_length]
      have := List.sum_take_add_sum_drop runs (runs.length - i)
      have h2 : ((runs.take (runs.length - i)).sum : ℝ) + (runs.drop (runs.length - i)).sum = runs.sum := by exact_mod_cast this
      linarith
    have h1 := h _ le_rfl
    have h2 := h (runs.length - i) (Nat.sub_le _ _)
    rw [Nat.cast_sub hi] at h2
    rw [e]
    have e2 : ∀ x y z n : ℝ, (x - y) / n - z / n = (x / n - n / n) - (y / n - (n - z) / n) := fun x y z n => by ring
    rw [e2]
    exact (abs_sub _ _).trans (by linarith)

/-- Inner against outer counts along the ring. -/
theorem ring_counts {runs : List ℕ} {ε : ℝ} (hd : ¬ S08.RingDiscrepancy runs ε) (t : Side) (h0 : 0 < runs.length) {m : ℕ}
    (hm : m ≤ (runWord t runs).length) :
    |(ct (runWord t runs) false m : ℝ) / runs.length - (ct (runWord t runs) true m : ℝ) / runs.length| ≤ 2 * ε + 1 / runs.length := by
  have h1 : ct (runWord t runs) true m ≤ runs.length := by rw [← run_true t runs]; exact ct_mono _ _ hm
  obtain ⟨i1, i2⟩ := word_sums (ord t runs) m hm
  change ((ord t runs).take (ct (runWord t runs) true m - 1)).sum ≤ ct (runWord t runs) false m at i1
  change ct (runWord t runs) false m ≤ ((ord t runs).take (ct (runWord t runs) true m)).sum at i2
  have k1 := ord_sums hd t (i := ct (runWord t runs) true m - 1) (by omega)
  have k2 := ord_sums hd t h1
  have hn : (0 : ℝ) < runs.length := by exact_mod_cast h0
  have j1 : (((ord t runs).take (ct (runWord t runs) true m - 1)).sum : ℝ) / runs.length ≤ (ct (runWord t runs) false m : ℝ) / runs.length :=
    div_le_div_of_nonneg_right (by exact_mod_cast i1) hn.le
  have j2 : (ct (runWord t runs) false m : ℝ) / runs.length ≤ (((ord t runs).take (ct (runWord t runs) true m)).sum : ℝ) / runs.length :=
    div_le_div_of_nonneg_right (by exact_mod_cast i2) hn.le
  have j3 : (ct (runWord t runs) true m : ℝ) / runs.length - 1 / runs.length ≤ ((ct (runWord t runs) true m - 1 : ℕ) : ℝ) / runs.length := by
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hn.le
    have : ct (runWord t runs) true m ≤ (ct (runWord t runs) true m - 1) + 1 := by omega
    have : (ct (runWord t runs) true m : ℝ) ≤ ((ct (runWord t runs) true m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have : 0 < 1 / (runs.length : ℝ) := by positivity
  rw [abs_le] at k1 k2 ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

end CriticalFK.P491.Rank

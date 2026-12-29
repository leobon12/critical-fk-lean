import CriticalFK.P1480
import CriticalFK.P1311Strand

/-! P1730: in the word of a face step with balanced slices, the letter number `i` of `m` stands over the outer base number `o` of `K` with
`o / K` near `i / m` (left) or `1 - i / m` (right). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1730
open I01 S03 P1117

/-- The outer number `b` and the count of inner letters up to the letter `i`. -/
theorem letter_count (l : List ℕ) : ∀ i < (blocks l).length, ∃ b < l.length, ((blocks l).take (i + 1)).count true = b + 1 ∧
    (l.take b).sum ≤ ((blocks l).take (i + 1)).count false ∧ ((blocks l).take (i + 1)).count false ≤ (l.take (b + 1)).sum := by
  induction l with
  | nil => intro i h; simp [blocks] at h
  | cons a l ih =>
    intro i hi
    have hb : blocks (a :: l) = true :: (List.replicate a false ++ blocks l) := by simp [blocks]
    have hlen : (blocks (a :: l)).length = a + 1 + (blocks l).length := by rw [hb]; simp; omega
    by_cases h : i ≤ a
    · refine ⟨0, by simp, ?_, by simp, ?_⟩
      · rw [hb, List.take_succ_cons, List.take_append_of_le_length (by simpa using h), List.take_replicate]
        simp [List.count_replicate]
      · rw [hb, List.take_succ_cons, List.take_append_of_le_length (by simpa using h), List.take_replicate]
        simp [h]
    · obtain ⟨b, h1, h2, h3, h4⟩ := ih (i - (a + 1)) (by omega)
      have ht : (blocks (a :: l)).take (i + 1) = true :: (List.replicate a false ++ (blocks l).take (i - (a + 1) + 1)) := by
        rw [hb, List.take_succ_cons, List.take_append, List.take_of_length_le (by simp; omega)]
        congr 3; simp; omega
      refine ⟨b + 1, by simp; omega, ?_, ?_, ?_⟩
      · rw [ht]; simp [List.count_append, List.count_replicate, h2]
      · rw [ht]; simp only [List.take_succ_cons, List.sum_cons, List.count_cons, List.count_append, List.count_replicate]; simp; omega
      · rw [ht]; simp only [List.take_succ_cons, List.sum_cons, List.count_cons, List.count_append, List.count_replicate]; simp; omega

theorem count_split (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp <;> omega

theorem blocks_length (l : List ℕ) : (blocks l).length = l.length + l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hb : blocks (a :: l) = true :: (List.replicate a false ++ blocks l) := by simp [blocks]
    rw [hb]; simp [ih]; omega

/-- The numbers. -/
theorem ratio_close {i b F K S E : ℝ} (hi : i + 1 = b + 1 + F) (hF : |F - b| ≤ E + 1) (hS : |S - K| ≤ E) (hb : 0 ≤ b) (hbK : b ≤ K)
    (hK : 0 < K) (hS0 : 0 ≤ S) : |b / K - i / (K + S)| ≤ (2 * E + 1) / K := by
  have hm : 0 < K + S := by linarith
  have e : b / K - i / (K + S) = (b * (S - K) - (F - b) * K) / (K * (K + S)) := by
    have : i = b + F := by linarith
    subst this; field_simp; ring
  have hE : 0 ≤ E := (abs_nonneg _).trans hS
  have h1 : |b * (S - K) - (F - b) * K| ≤ (2 * E + 1) * K := by
    have h2 : |b * (S - K)| ≤ K * E := by rw [abs_mul, abs_of_nonneg hb]; exact mul_le_mul hbK hS (abs_nonneg _) hK.le
    have h3 : |(F - b) * K| ≤ (E + 1) * K := by rw [abs_mul, abs_of_pos hK]; exact mul_le_mul_of_nonneg_right hF hK.le
    calc _ ≤ |b * (S - K)| + |(F - b) * K| := abs_sub _ _
      _ ≤ _ := by linarith
  rw [e, abs_div, abs_of_pos (mul_pos hK hm), div_le_div_iff₀ (mul_pos hK hm) hK]
  calc _ ≤ (2 * E + 1) * K * K := mul_le_mul_of_nonneg_right h1 hK.le
    _ ≤ (2 * E + 1) * (K * (K + S)) := by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * E + 1) hK.le) hS0]

/-- **The place of a letter.** -/
theorem letter_place (left : Bool) (runs : List ℕ) {E : ℝ}
    (hbal : ∀ lo hi : ℕ, lo ≤ hi → hi ≤ runs.length → |((((runs.drop lo).take (hi - lo)).sum : ℕ) : ℝ) - ((hi : ℝ) - lo)| ≤ E)
    (i : Fin (runWord (if left then .left else .right) runs).length) :
    P1351.baseAt (if left then .left else .right) runs i < runs.length ∧
    |(P1351.baseAt (if left then .left else .right) runs i : ℝ) / runs.length -
      P1480.turnTo left (1 - (i.val : ℝ) / (runWord (if left then .left else .right) runs).length)| ≤ (2 * E + 2) / runs.length := by
  have b0 := hbal 0 runs.length (Nat.zero_le _) le_rfl
  simp only [List.drop_zero, Nat.sub_zero, List.take_length, Nat.cast_zero, sub_zero] at b0
  have hE : 0 ≤ E := (abs_nonneg _).trans b0
  cases left
  · have hw : runWord (if false = true then .left else .right) runs = blocks runs.reverse := by rw [runWord_blocks]; simp
    obtain ⟨iv, hiv⟩ := i
    have hiv' := hiv
    rw [hw] at hiv'
    obtain ⟨b, h1, h2, h3, h4⟩ := letter_count runs.reverse iv hiv'
    rw [List.length_reverse] at h1
    have hbase : P1351.baseAt (if false = true then .left else .right) runs iv = runs.length - 1 - b := by
      unfold P1351.baseAt
      rw [ite_eq_right (by simp), hw, h2]; omega
    dsimp only
    rw [hbase, hw, blocks_length, List.length_reverse, List.sum_reverse]
    refine ⟨by omega, ?_⟩
    have hs := count_split ((blocks runs.reverse).take (iv + 1))
    rw [List.length_take, min_eq_left (by omega), h2] at hs
    have g1 := hbal (runs.length - b) runs.length (by omega) le_rfl
    have g2 := hbal (runs.length - (b + 1)) runs.length (by omega) le_rfl
    rw [List.take_of_length_le (by simp)] at g1 g2
    rw [List.take_reverse, List.sum_reverse] at h3 h4
    have hK : (0 : ℝ) < runs.length := by exact_mod_cast (Nat.zero_le _).trans_lt h1
    have h3' : (((runs.drop (runs.length - b)).sum : ℕ) : ℝ) ≤ (((blocks runs.reverse).take (iv + 1)).count false : ℕ) := by exact_mod_cast h3
    have h4' : ((((blocks runs.reverse).take (iv + 1)).count false : ℕ) : ℝ) ≤ ((runs.drop (runs.length - (b + 1))).sum : ℕ) := by exact_mod_cast h4
    rw [Nat.cast_sub h1.le] at g1
    rw [Nat.cast_sub (by omega)] at g2
    rw [Nat.cast_add, Nat.cast_one] at g2
    have hr := ratio_close (i := iv) (b := b) (F := (((blocks runs.reverse).take (iv + 1)).count false : ℕ)) (K := runs.length)
      (S := (runs.sum : ℕ)) (E := E) (by exact_mod_cast hs.symm) (by
        rw [abs_le] at *; constructor <;> linarith [g1.1, g1.2, g2.1, g2.2]) b0 (Nat.cast_nonneg _) (by exact_mod_cast h1.le) hK (Nat.cast_nonneg _)
    have e1 : ((runs.length - 1 - b : ℕ) : ℝ) / runs.length = 1 - b / runs.length - 1 / runs.length := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; field_simp; ring
    unfold P1480.turnTo
    rw [ite_eq_right (by simp), e1, Nat.cast_add]
    have e2 : (2 * E + 2) / (runs.length : ℝ) = (2 * E + 1) / runs.length + 1 / runs.length := by rw [← add_div]; congr 1; ring
    have h5 : 0 < 1 / (runs.length : ℝ) := by positivity
    rw [e2]
    rw [abs_le] at hr ⊢
    constructor <;> linarith [hr.1, hr.2]
  · have hw : runWord (if true = true then .left else .right) runs = blocks runs := by rw [runWord_blocks]; simp
    obtain ⟨iv, hiv⟩ := i
    have hiv' := hiv
    rw [hw] at hiv'
    obtain ⟨b, h1, h2, h3, h4⟩ := letter_count runs iv hiv'
    have hbase : P1351.baseAt (if true = true then .left else .right) runs iv = b := by
      unfold P1351.baseAt
      rw [ite_eq_left (by simp), hw, h2]; omega
    dsimp only
    rw [hbase, hw, blocks_length]
    refine ⟨h1, ?_⟩
    have hs := count_split ((blocks runs).take (iv + 1))
    rw [List.length_take, min_eq_left (by omega), h2] at hs
    have g1 := hbal 0 b (Nat.zero_le _) h1.le
    have g2 := hbal 0 (b + 1) (Nat.zero_le _) h1
    simp only [List.drop_zero, Nat.sub_zero, Nat.cast_zero, sub_zero] at g1 g2
    rw [Nat.cast_add, Nat.cast_one] at g2
    have hK : (0 : ℝ) < runs.length := by exact_mod_cast (Nat.zero_le _).trans_lt h1
    have h3' : (((runs.take b).sum : ℕ) : ℝ) ≤ (((blocks runs).take (iv + 1)).count false : ℕ) := by exact_mod_cast h3
    have h4' : ((((blocks runs).take (iv + 1)).count false : ℕ) : ℝ) ≤ ((runs.take (b + 1)).sum : ℕ) := by exact_mod_cast h4
    have hr := ratio_close (i := iv) (b := b) (F := (((blocks runs).take (iv + 1)).count false : ℕ)) (K := runs.length)
      (S := (runs.sum : ℕ)) (E := E) (by exact_mod_cast hs.symm) (by
        rw [abs_le] at *; constructor <;> linarith [g1.1, g1.2, g2.1, g2.2]) b0 (Nat.cast_nonneg _) (by exact_mod_cast h1.le) hK (Nat.cast_nonneg _)
    unfold P1480.turnTo
    rw [ite_eq_left rfl, Nat.cast_add]
    have e2 : (2 * E + 2) / (runs.length : ℝ) = (2 * E + 1) / runs.length + 1 / runs.length := by rw [← add_div]; congr 1; ring
    have h5 : 0 < 1 / (runs.length : ℝ) := by positivity
    rw [e2]
    rw [abs_le] at hr ⊢
    constructor <;> linarith [hr.1, hr.2]

end CriticalFK.P1730
#print axioms CriticalFK.P1730.letter_place

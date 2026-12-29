import CriticalFK.S03DefsGluing

/-! Uniform ring words: comparison with independent letters and a uniform rank estimate. -/
noncomputable section
open scoped BigOperators Classical
namespace CriticalFK.P161

lemma poisson_mode (k j : ℕ) : k.factorial * k ^ j ≤ j.factorial * k ^ k := by
  rcases le_total k j with h | h
  · have := Nat.factorial_mul_pow_sub_le_factorial h
    calc k.factorial * k ^ j = (k.factorial * k ^ (j - k)) * k ^ k := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ _ := Nat.mul_le_mul_right _ this
  · have h1 := Nat.factorial_mul_descFactorial (n := k) (k := k - j) (Nat.sub_le _ _)
    rw [show k - (k - j) = j by omega] at h1
    have h2 := Nat.descFactorial_le_pow k (k - j)
    calc k.factorial * k ^ j = j.factorial * (k.descFactorial (k - j) * k ^ j) := by
          rw [← h1]; ring
      _ ≤ j.factorial * (k ^ (k - j) * k ^ j) := by gcongr
      _ = _ := by rw [← pow_add]; congr 2; omega

/-- The binomial mode, up to the number of terms. -/
lemma binomial_mode (k l : ℕ) :
    (k + l) ^ (k + l) ≤ (k + l + 1) * ((k + l).choose k * (k ^ k * l ^ l)) := by
  rw [add_pow]
  refine (Finset.sum_le_card_nsmul _ _ ((k + l).choose k * (k ^ k * l ^ l)) fun j hj => ?_).trans
    (by simp)
  have hj' : j ≤ k + l := by have := Finset.mem_range.mp hj; omega
  have e1 := Nat.choose_mul_factorial_mul_factorial hj'
  have e2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)
  rw [Nat.add_sub_cancel_left] at e2
  have h1 := poisson_mode k j
  have h2 := poisson_mode l (k + l - j)
  have hpos : 0 < j.factorial * (k + l - j).factorial * (k.factorial * l.factorial) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc k ^ j * l ^ (k + l - j) * (k + l).choose j *
        (j.factorial * (k + l - j).factorial * (k.factorial * l.factorial))
      = ((k + l).choose j * j.factorial * (k + l - j).factorial) *
        ((k.factorial * k ^ j) * (l.factorial * l ^ (k + l - j))) := by ring
    _ ≤ (k + l).factorial * ((j.factorial * k ^ k) * ((k + l - j).factorial * l ^ l)) := by
        rw [e1]; gcongr
    _ = _ := by rw [← e2]; ring

/-- Independent letters: weight of one word. -/
def wordW {N : ℕ} (p q : ℝ) (w : Fin N → Bool) : ℝ := ∏ j, if w j then p else q

lemma sum_words {N : ℕ} (φ : Fin N → Bool → ℝ) :
    ∑ w : Fin N → Bool, ∏ j, φ j (w j) = ∏ j, (φ j true + φ j false) := by
  have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset Bool)) φ
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  exact Finset.prod_congr rfl fun j _ => by simp

/-- Number of true letters strictly before position `i`. -/
def rankT {N : ℕ} (w : Fin N → Bool) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => j.val < i ∧ w j = true)).card

lemma mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

lemma exp_two_point {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (ht : |t| ≤ 1) :
    p * Real.exp (t * q) + q * Real.exp (t * -p) ≤ Real.exp (t ^ 2) := by
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  have ha : |t * q| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hq]; exact mul_le_one_aux ht hq hq1
  have hb : |t * -p| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hp]; exact mul_le_one_aux ht hp hp1
  have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ha)).2
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hb)).2
  have h3 := Real.add_one_le_exp (t ^ 2)
  have h4 : p * q ^ 2 + q * p ^ 2 ≤ 1 := by
    have : p * q ^ 2 + q * p ^ 2 = p * q := by
      have : p * q ^ 2 + q * p ^ 2 = p * q * (p + q) := by ring
      rw [this, hpq, mul_one]
    rw [this]; exact mul_le_one_aux hp1 hq hq1
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg t)
  nlinarith [mul_le_mul_of_nonneg_left h1 hp, mul_le_mul_of_nonneg_left h2 hq]

/-- Exponential moment of the centred rank under independent letters. -/
lemma rank_mgf {N : ℕ} {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (ht : |t| ≤ 1)
    (i : ℕ) (hi : i ≤ N) :
    ∑ w : Fin N → Bool, wordW p q w * Real.exp (t * ((rankT w i : ℝ) - i * p)) ≤
      Real.exp (t ^ 2 * N) := by
  have hcard : (i : ℝ) = ∑ j : Fin N, if j.val < i then (1 : ℝ) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < i then (1 : ℝ) else 0) N,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have : (Finset.range N).filter (· < i) = Finset.range i := by ext; simp; omega
    rw [this, Finset.card_range]
  have e : ∀ w : Fin N → Bool, wordW p q w * Real.exp (t * ((rankT w i : ℝ) - i * p)) =
      ∏ j : Fin N, (if w j then p else q) *
        Real.exp (if j.val < i then t * (if w j then q else -p) else 0) := by
    intro w
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, wordW]
    congr 2
    rw [rankT, Finset.card_filter, Nat.cast_sum]
    conv_lhs => rw [hcard]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : j.val < i <;> cases h2 : w j <;> simp [h1]
    left; linarith
  simp_rw [e]
  rw [sum_words (fun j b => (if b then p else q) *
    Real.exp (if j.val < i then t * (if b then q else -p) else 0))]
  calc _ ≤ ∏ _j : Fin N, Real.exp (t ^ 2) := by
        refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
        by_cases h1 : j.val < i
        · simpa [h1] using exp_two_point hp hq hpq ht
        · simpa [h1, hpq] using sq_nonneg t
    _ = _ := by simp [← Real.exp_nat_mul, mul_comm]

end CriticalFK.P161

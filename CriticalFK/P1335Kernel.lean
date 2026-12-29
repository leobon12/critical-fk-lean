import CriticalFK.S03DefsKernels

/-! P1335: every atom of the ring kernel is at most the inverse square root of the length of the ring. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1335

theorem binom_even (n : ℕ) : Nat.centralBinom n ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos n.succ_pos 2)
    change (n + 1) ^ 2 * _ ≤ (n + 1) ^ 2 * _
    calc (n + 1) ^ 2 * (Nat.centralBinom (n + 1) ^ 2 * (2 * (n + 1) + 1)) = ((n + 1) * Nat.centralBinom (n + 1)) ^ 2 * (2 * n + 3) := by ring
      _ = 4 * ((2 * n + 1) * (2 * n + 3)) * (Nat.centralBinom n ^ 2 * (2 * n + 1)) := by rw [h]; ring
      _ ≤ 4 * (4 * (n + 1) ^ 2) * 16 ^ n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by nlinarith)) ih
      _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by ring

theorem binom_le (m k : ℕ) : m.choose k ^ 2 * (m + 1) ≤ 4 ^ m := by
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.choose_le_middle k m) 2)) ?_
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
  · have h := binom_even n
    rw [Nat.mul_div_cancel_left n (by norm_num), ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
    exact h
  · have h := binom_even (n + 1)
    have h1 : (2 * n + 1) / 2 = n := by omega
    have h2 : Nat.centralBinom (n + 1) = 2 * (2 * n + 1).choose n := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.choose_succ_succ, Nat.choose_symm_half]; ring
    rw [h1]
    rw [h2] at h
    have h3 : (4:ℕ) ^ (2 * n + 1) = 4 * 16 ^ n := by rw [pow_succ, pow_mul]; norm_num; ring
    have h4 : (16:ℕ) ^ (n + 1) = 16 * 16 ^ n := by ring
    rw [h3]; rw [h4] at h
    nlinarith

theorem kernel_le (k l : ℕ) : S03.ringKernel k l ≤ 1 / Real.sqrt (k + l + 1) := by
  have hs : 0 < Real.sqrt ((k:ℝ) + l + 1) := Real.sqrt_pos.2 (by positivity)
  rw [le_div_iff₀ hs]
  unfold S03.ringKernel
  have h : (((k + l).choose k : ℕ) : ℝ) ^ 2 * ((k:ℝ) + l + 1) ≤ 4 ^ (k + l) := by exact_mod_cast binom_le (k + l) k
  have h2 : ((((k + l).choose k : ℕ) : ℝ) * (1 / 2) ^ (k + l) * Real.sqrt ((k:ℝ) + l + 1)) ^ 2 ≤ 1 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (k + l) 2, pow_mul]
    have h3 : ((1:ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
    rw [h3]
    calc _ = (((k + l).choose k : ℕ) : ℝ) ^ 2 * ((k:ℝ) + l + 1) * (1 / 4) ^ (k + l) := by ring
      _ ≤ 4 ^ (k + l) * (1 / 4) ^ (k + l) := by gcongr
      _ = 1 := by rw [← mul_pow]; norm_num
  by_contra hc
  push Not at hc
  nlinarith

end CriticalFK.P1335

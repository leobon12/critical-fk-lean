import CriticalFK.P122Walk

/-! The two real series: logarithms against `n^(-5/4)`, and exponentials against a Gaussian. -/

noncomputable section
open Filter Topology
open scoped Classical

namespace CriticalFK.P122

lemma summable_scales (m : ℕ) : Summable fun n : ℕ =>
    (1 + Real.log (2 + ((n + 5 : ℕ) : ℝ))) ^ m * ((n + 5 : ℕ) : ℝ) ^ (-(5/4 : ℝ)) := by
  have hs : Summable fun n : ℕ => ((n + 5 : ℕ) : ℝ) ^ (-(9/8 : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(9/8 : ℝ))) 5).2
      (Real.summable_nat_rpow.2 (by norm_num))
  set e : ℝ := 1 / (8 * (m + 1)) with he
  have he0 : 0 < e := by positivity
  have hem : e * m ≤ 1 / 8 := by
    rw [he, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (hs.mul_left ((1 + 2 ^ e / e) ^ m))
  · have : 0 ≤ Real.log (2 + ((n + 5 : ℕ) : ℝ)) :=
      Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (n + 5); linarith)
    positivity
  · set N : ℝ := ((n + 5 : ℕ) : ℝ) with hN
    have hN5 : 5 ≤ N := by rw [hN]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hN0 : 0 < N := by linarith
    have hL0 : 0 ≤ Real.log (2 + N) := Real.log_nonneg (by linarith)
    have h1 : Real.log (2 + N) ≤ 2 ^ e / e * N ^ e := by
      refine (Real.log_le_rpow_div (by linarith) he0).trans ?_
      rw [div_mul_eq_mul_div, ← Real.mul_rpow (by norm_num) hN0.le]
      gcongr; linarith
    have h2 : 1 ≤ N ^ e := Real.one_le_rpow (by linarith) he0.le
    have h3 : 1 + Real.log (2 + N) ≤ (1 + 2 ^ e / e) * N ^ e := by linarith
    have h4 : (N ^ e) ^ m ≤ N ^ (1/8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hem
    calc (1 + Real.log (2 + N)) ^ m * N ^ (-(5/4 : ℝ))
        ≤ ((1 + 2 ^ e / e) * N ^ e) ^ m * N ^ (-(5/4 : ℝ)) := by gcongr
      _ = (1 + 2 ^ e / e) ^ m * ((N ^ e) ^ m * N ^ (-(5/4 : ℝ))) := by rw [mul_pow]; ring
      _ ≤ (1 + 2 ^ e / e) ^ m * (N ^ (1/8 : ℝ) * N ^ (-(5/4 : ℝ))) := by gcongr
      _ = _ := by rw [← Real.rpow_add hN0]; norm_num

lemma summable_bands {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) (m : ℕ) : Summable fun J : ℕ =>
    Real.exp (K * (J + 1)) * (K * (J + 1) + 1) ^ m * Real.exp (-(r * ((J : ℝ) + 1) ^ 2)) := by
  set D : ℝ := K + m * K + 1 with hD
  refine Summable.of_nonneg_of_le (fun J => by positivity) (fun J => ?_)
    (Real.summable_exp_neg_nat.mul_left (Real.exp (m * 1 + D ^ 2 / (4 * r))))
  have h1 : (K * ((J : ℝ) + 1) + 1) ^ m ≤ Real.exp (m * (K * (J + 1) + 1)) := by
    rw [Real.exp_nat_mul]
    have := Real.add_one_le_exp (K * ((J : ℝ) + 1) + 1)
    gcongr; linarith
  calc Real.exp (K * (J + 1)) * (K * (J + 1) + 1) ^ m * Real.exp (-(r * ((J : ℝ) + 1) ^ 2))
      ≤ Real.exp (K * (J + 1)) * Real.exp (m * (K * (J + 1) + 1)) *
        Real.exp (-(r * ((J : ℝ) + 1) ^ 2)) := by gcongr
    _ ≤ Real.exp (m * 1 + D ^ 2 / (4 * r)) * Real.exp (-(J : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have h2 : D * ((J : ℝ) + 1) - r * ((J : ℝ) + 1) ^ 2 ≤ D ^ 2 / (4 * r) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (D - 2 * r * ((J : ℝ) + 1))]
        have h3 : D * ((J : ℝ) + 1) = K * (J + 1) + m * (K * (J + 1)) + (J + 1) := by
          rw [hD]; ring
        linarith

end CriticalFK.P122

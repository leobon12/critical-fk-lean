import CriticalFK.F10RawTails
import CriticalFK.F10LogScale
import Mathlib.Topology.Order.LiminfLimsup

/-! Uniform logarithmic envelopes and the unshifted tail asymptotics. -/
noncomputable section
open Set Filter
open scoped Topology
namespace CriticalFK.F10

theorem rawWeight_negative_asymptotic_unshifted :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / Real.log n) *
      (rawWeight (-(n : ℤ))).toReal) atTop (𝓝 (2 / Real.pi ^ 2)) := by
  apply log_square_asymptotic_unshift _ _ 2
  simpa only [Nat.cast_add, Nat.cast_ofNat, neg_add, sub_eq_add_neg] using
    rawWeight_negative_asymptotic

theorem rawWeight_positive_asymptotic_unshifted :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / Real.log n) *
      (rawWeight (n : ℤ)).toReal) atTop (𝓝 (2 / Real.pi ^ 2)) := by
  apply log_square_asymptotic_unshift _ _ 2
  simpa only [Nat.cast_add, Nat.cast_ofNat] using rawWeight_positive_asymptotic

theorem log_square_envelope (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (c : ℝ)
    (h : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / Real.log n) * f n) atTop (𝓝 c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n : ℝ) ^ 2 * f n ≤ C * Real.log (n + 2) := by
  obtain ⟨M, hM⟩ := h.bddAbove_range
  let C := max (max M 1) (f 1 / Real.log 3)
  have hC : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    ((le_max_right M 1).trans (le_max_left _ _))
  refine ⟨C, hC, fun n => ?_⟩
  have hlog2 : 0 < Real.log ((n : ℝ) + 2) :=
    Real.log_pos (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  rcases n with _ | n
  · simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add]
    simpa only [Nat.cast_zero, zero_add] using mul_nonneg hC.le hlog2.le
  rcases n with _ | n
  · norm_num only [Nat.cast_one, one_pow, one_mul, show (1 : ℝ) + 2 = 3 by norm_num]
    exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))).mp (le_max_right _ _)
  have hn1 : (1 : ℝ) < (n + 1 + 1 : ℕ) := by exact_mod_cast (show 1 < n + 1 + 1 by omega)
  have hnlog : 0 < Real.log (n + 1 + 1 : ℕ) := Real.log_pos hn1
  have hbound := hM (mem_range_self (n + 1 + 1))
  have hdiv : ((n + 1 + 1 : ℕ) : ℝ) ^ 2 * f (n + 1 + 1) / Real.log (n + 1 + 1 : ℕ) ≤ C := by
    calc
      _ = (((n + 1 + 1 : ℕ) : ℝ) ^ 2 / Real.log (n + 1 + 1 : ℕ)) * f (n + 1 + 1) := by ring
      _ ≤ M := hbound
      _ ≤ C := (le_max_left M 1).trans (le_max_left _ _)
  calc
    _ ≤ C * Real.log (n + 1 + 1 : ℕ) := (div_le_iff₀ hnlog).mp hdiv
    _ ≤ C * Real.log (((n + 1 + 1 : ℕ) : ℝ) + 2) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact Real.log_le_log (by positivity) (by linarith)

theorem rawWeight_logarithmic_envelope :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (n : ℝ) ^ 2 * (rawWeight (n : ℤ)).toReal ≤ C * Real.log (n + 2) ∧
      (n : ℝ) ^ 2 * (rawWeight (-(n : ℤ))).toReal ≤ C * Real.log (n + 2) := by
  obtain ⟨Cplus, hCplus, hplus⟩ := log_square_envelope
    (fun n => (rawWeight (n : ℤ)).toReal) (fun n => ENNReal.toReal_nonneg) _
    rawWeight_positive_asymptotic_unshifted
  obtain ⟨Cminus, hCminus, hminus⟩ := log_square_envelope
    (fun n => (rawWeight (-(n : ℤ))).toReal) (fun n => ENNReal.toReal_nonneg) _
    rawWeight_negative_asymptotic_unshifted
  refine ⟨max Cplus Cminus, lt_of_lt_of_le hCplus (le_max_left _ _), fun n => ⟨?_, ?_⟩⟩
  · exact (hplus n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith : (1 : ℝ) ≤ n + 2)))
  · exact (hminus n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith : (1 : ℝ) ≤ n + 2)))

end CriticalFK.F10

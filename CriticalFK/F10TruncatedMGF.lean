import CriticalFK.F10TruncatedExponential

/-! The truncated exponential moment, in the kernel form used by the maximal bound. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

theorem truncatedWeight_ne_top (N : ℕ) (z : ℤ) : truncatedWeight N z ≠ ⊤ := by
  unfold truncatedWeight
  split_ifs
  · exact rawWeight_ne_top z
  · simp

theorem truncated_mgf_real_summable {N : ℕ} {θ : ℝ} (hθ : |θ| * N ≤ 1) :
    Summable (fun z : ℤ => (truncatedWeight N z).toReal * Real.exp (θ * z)) := by
  apply Summable.of_nonneg_of_le (fun z => by positivity) _
    (rawWeight_real_summable.mul_right (Real.exp 1))
  intro z
  unfold truncatedWeight
  split_ifs with hz
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (cutoff_exponent_bound hθ hz))
  · simp only [ENNReal.toReal_zero, zero_mul]
    positivity

theorem truncated_mgf_bound {N : ℕ} {θ C : ℝ} (hθ : |θ| * N ≤ 1) (hC : 0 ≤ C)
    (hbound : ∀ n : ℕ,
      (n : ℝ) ^ 2 * (rawWeight (n : ℤ)).toReal ≤ C * Real.log (n + 2) ∧
      (n : ℝ) ^ 2 * (rawWeight (-(n : ℤ))).toReal ≤ C * Real.log (n + 2)) :
    (∑' z : ℤ, truncatedWeight N z * ENNReal.ofReal (Real.exp (θ * z))) ≤
      ENNReal.ofReal (Real.exp (|θ| * rawDriftBound +
        θ ^ 2 * (2 * C * (N + 1) * Real.log (N + 2)))) := by
  have hs := truncated_mgf_real_summable hθ
  have hd := truncatedExponentialDifference_summable hθ
  have hsum : (∑' z : ℤ, (truncatedWeight N z).toReal * Real.exp (θ * z)) ≤
      1 + ∑' z : ℤ, truncatedExponentialDifference N θ z := by
    rw [← rawWeight_real_sum, ← rawWeight_real_summable.tsum_add hd]
    apply Summable.tsum_le_tsum _ hs (rawWeight_real_summable.add hd)
    intro z
    unfold truncatedWeight truncatedExponentialDifference
    split_ifs with hz
    · nlinarith
    · simp only [ENNReal.toReal_zero, zero_mul, add_zero]
      exact ENNReal.toReal_nonneg
  have hreal := hsum.trans (add_le_add le_rfl (truncatedExponentialDifference_bound hθ hC hbound))
  have hexp : (∑' z : ℤ, (truncatedWeight N z).toReal * Real.exp (θ * z)) ≤
      Real.exp (|θ| * rawDriftBound + θ ^ 2 * (2 * C * (N + 1) * Real.log (N + 2))) :=
    hreal.trans (by simpa only [add_comm] using Real.add_one_le_exp (|θ| * rawDriftBound + θ ^ 2 * (2 * C * (N + 1) * Real.log (N + 2))))
  calc
    _ = ∑' z : ℤ, ENNReal.ofReal ((truncatedWeight N z).toReal * Real.exp (θ * z)) := by
      apply tsum_congr
      intro z
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (truncatedWeight_ne_top N z)]
    _ = ENNReal.ofReal (∑' z : ℤ, (truncatedWeight N z).toReal * Real.exp (θ * z)) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun z => by positivity) hs).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hexp

theorem truncated_mgf_logarithmic : ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ θ : ℝ, |θ| ≤ 1 / N →
      (∑' z : ℤ, truncatedWeight N z * ENNReal.ofReal (Real.exp (θ * z))) ≤
        ENNReal.ofReal (Real.exp (A * Real.log (N + 2) / N)) := by
  obtain ⟨C, hC, hb⟩ := rawWeight_logarithmic_envelope
  let A : ℝ := rawDriftBound / Real.log 2 + 4 * C
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A, by dsimp [A]; exact add_pos (div_pos rawDriftBound_pos hlog2) (by positivity), ?_⟩
  intro N hN θ hθ
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have hθN : |θ| * N ≤ 1 := (le_div_iff₀ hNp).mp hθ
  apply (truncated_mgf_bound hθN hC.le hb).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hlog : Real.log 2 ≤ Real.log (N + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog0 : 0 ≤ Real.log (N + 2) := by linarith
  have hs : θ ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
    nlinarith [sq_abs θ, abs_nonneg θ]
  have h1 := mul_le_mul_of_nonneg_right hθ rawDriftBound_pos.le
  have h2 := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ 2 * C * (N + 1) * Real.log (N + 2) by positivity)
  have h3 : rawDriftBound ≤ rawDriftBound / Real.log 2 * Real.log (N + 2) := by
    have h := mul_le_mul_of_nonneg_left hlog (div_pos rawDriftBound_pos hlog2).le
    simpa only [div_mul_cancel₀ _ hlog2.ne'] using h
  have h4 : 2 * C * (N + 1) ≤ 4 * C * N := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right h4 hlog0
  dsimp [A]
  calc
    _ ≤ (1 / (N : ℝ)) * rawDriftBound + (1 / (N : ℝ)) ^ 2 *
        (2 * C * (N + 1) * Real.log (N + 2)) := add_le_add h1 h2
    _ ≤ (rawDriftBound / Real.log 2 + 4 * C) * Real.log (N + 2) / N := by
      calc
        _ ≤ (1 / (N : ℝ)) * (rawDriftBound / Real.log 2 * Real.log (N + 2)) +
            (1 / (N : ℝ)) ^ 2 * (4 * C * N * Real.log (N + 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity))
            (mul_le_mul_of_nonneg_left h5 (by positivity))
        _ = _ := by field_simp

end CriticalFK.F10

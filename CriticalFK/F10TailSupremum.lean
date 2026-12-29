import CriticalFK.F10TailEnvelope
import CriticalFK.F10RawRealLaw

/-! Uniform atom bounds beyond a cutoff. -/
noncomputable section
namespace CriticalFK.F10

theorem logarithmic_tail_ratio {N x : ℝ} (hN : 1 ≤ N) (hNx : N ≤ x) :
    Real.log (x + 2) * N ^ 2 ≤ (Real.log (N + 2) + 1) * x ^ 2 := by
  have hNp : 0 < N := by linarith
  have hxp : 0 < x := by linarith
  have hNp2 : 0 < N + 2 := by linarith
  have hxp2 : 0 < x + 2 := by linarith
  have hr : 1 ≤ x / N := (le_div_iff₀ hNp).mpr (by linarith)
  have hr' : (x + 2) / (N + 2) ≤ x / N := by
    apply (div_le_div_iff₀ hNp2 hNp).mpr
    nlinarith
  have hl := Real.log_le_sub_one_of_pos (div_pos hxp2 hNp2)
  rw [Real.log_div hxp2.ne' hNp2.ne'] at hl
  have hlN : 0 ≤ Real.log (N + 2) := Real.log_nonneg (by linarith)
  have hl1 : Real.log (x + 2) ≤ (Real.log (N + 2) + 1) * (x / N) := by
    have hh := mul_le_mul_of_nonneg_left hr hlN
    nlinarith
  have hl2 : Real.log (x + 2) ≤ (Real.log (N + 2) + 1) * (x / N) ^ 2 := by
    apply hl1.trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith
  have h := mul_le_mul_of_nonneg_right hl2 (sq_nonneg N)
  convert! h using 1 <;> field_simp <;> ring

theorem rawWeight_integer_envelope {C : ℝ}
    (hb : ∀ n : ℕ,
      (n : ℝ) ^ 2 * (rawWeight (n : ℤ)).toReal ≤ C * Real.log (n + 2) ∧
      (n : ℝ) ^ 2 * (rawWeight (-(n : ℤ))).toReal ≤ C * Real.log (n + 2)) (z : ℤ) :
    |(z : ℝ)| ^ 2 * (rawWeight z).toReal ≤ C * Real.log (|(z : ℝ)| + 2) := by
  rcases le_total 0 z with hz | hz
  · have he : (z.natAbs : ℤ) = z := by rw [Int.natCast_natAbs, abs_of_nonneg hz]
    have he' : (z.natAbs : ℝ) = |(z : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    simpa only [he, he'] using (hb z.natAbs).1
  · have he : -(z.natAbs : ℤ) = z := by rw [Int.natCast_natAbs, abs_of_nonpos hz, neg_neg]
    have he' : (z.natAbs : ℝ) = |(z : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    simpa only [he, he'] using (hb z.natAbs).2

theorem rawWeight_tail_supremum : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ z : ℤ, (N : ℝ) < |(z : ℝ)| →
      rawWeight z ≤ ENNReal.ofReal (C * (Real.log (N + 2) + 1) / (N : ℝ) ^ 2) := by
  obtain ⟨C, hC, hb⟩ := rawWeight_logarithmic_envelope
  refine ⟨C, hC, ?_⟩
  intro N hN z hz
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have hzp : 0 < |(z : ℝ)| := by linarith
  have henv := rawWeight_integer_envelope hb z
  have hlog := logarithmic_tail_ratio hNr hz.le
  have hq : (rawWeight z).toReal ≤ C * (Real.log (N + 2) + 1) / (N : ℝ) ^ 2 := by
    calc
      _ ≤ C * Real.log (|(z : ℝ)| + 2) / |(z : ℝ)| ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hzp)).mpr (by nlinarith)
      _ ≤ _ := by
        apply (div_le_div_iff₀ (sq_pos_of_pos hzp) (sq_pos_of_pos hNp)).mpr
        have h := mul_le_mul_of_nonneg_left hlog hC.le
        nlinarith
  rw [← ENNReal.ofReal_toReal (rawWeight_ne_top z)]
  exact ENNReal.ofReal_le_ofReal hq

end CriticalFK.F10

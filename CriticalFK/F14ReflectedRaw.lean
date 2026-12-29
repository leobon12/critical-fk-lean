import CriticalFK.F14ReflectedLimit
import CriticalFK.F10SignedDrift

namespace CriticalFK.F14
open Real Filter F10
open scoped Topology

noncomputable def asymmetricLogTerm (N n : ℕ) : ℝ :=
  ((F10.rawWeight (n : ℤ)).toReal - (F10.rawWeight (-(n : ℤ))).toReal) *
    log (1 + (n : ℝ) / N)

lemma asymmetricLogTerm_bound {N : ℕ} (hN : 0 < N) (n : ℕ) :
    |asymmetricLogTerm N n| ≤ (N : ℝ)⁻¹ * |rawDriftPair n| := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : |log (1 + (n : ℝ) / N)| ≤ (n : ℝ) / N := by
    rw [abs_of_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity)))]
    have h := log_le_sub_one_of_pos (show 0 < 1 + (n : ℝ) / N by positivity)
    linarith
  rw [asymmetricLogTerm, abs_mul]
  calc
    _ ≤ |(F10.rawWeight (n : ℤ)).toReal - (F10.rawWeight (-(n : ℤ))).toReal| * ((n : ℝ) / N) :=
      mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
    _ = _ := by simp [rawDriftPair, abs_mul]; ring

lemma asymmetricLogTerm_summable (N : ℕ) : Summable (asymmetricLogTerm N) := by
  by_cases hN : N = 0
  · subst N
    have he : asymmetricLogTerm 0 = fun _ => 0 := by funext n; simp [asymmetricLogTerm]
    rw [he]
    exact summable_zero
  apply Summable.of_norm_bounded (rawDriftPair_norm_summable.mul_left (N : ℝ)⁻¹)
  intro n
  simpa only [Real.norm_eq_abs] using asymmetricLogTerm_bound (Nat.pos_of_ne_zero hN) n

lemma asymmetricLogSum_bound {N : ℕ} (hN : 0 < N) :
    |∑' n, asymmetricLogTerm N n| ≤ (N : ℝ)⁻¹ * rawDriftBound := by
  have hs := asymmetricLogTerm_summable N
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ ∑' n, |asymmetricLogTerm N n| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n, (N : ℝ)⁻¹ * |rawDriftPair n| :=
      Summable.tsum_le_tsum (asymmetricLogTerm_bound hN)
        (by simpa only [Real.norm_eq_abs] using hs.norm)
        (rawDriftPair_norm_summable.mul_left _)
    _ = (N : ℝ)⁻¹ * ∑' n, |rawDriftPair n| := tsum_mul_left
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
      unfold rawDriftBound
      linarith

lemma asymmetric_log_generator_limit :
    Tendsto (fun N : ℕ => ((N : ℝ) / log N) * ∑' n, asymmetricLogTerm N n)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun N : ℕ => rawDriftBound / log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply squeeze_zero_norm' _ hz
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlN : 0 < log (N : ℝ) := log_pos hn
  have hn0 : (N : ℝ) ≠ 0 := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) / log N)]
  calc
    _ ≤ ((N : ℝ) / log N) * ((N : ℝ)⁻¹ * rawDriftBound) :=
      mul_le_mul_of_nonneg_left (asymmetricLogSum_bound (by omega)) (by positivity)
    _ = _ := by field_simp

/-- The full reflected raw logarithmic generator, including the summable
asymmetry of the lattice law, vanishes on the critical time scale. -/
lemma raw_reflected_log_generator_limit :
    Tendsto (fun N : ℕ => ((N : ℝ) / log N) *
      ∑' n : ℕ, ((F10.rawWeight (n : ℤ)).toReal * log (1 + (n : ℝ) / N) +
        (F10.rawWeight (-(n : ℤ))).toReal * log (1 - (n : ℝ) / N)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, henv⟩ := F10.rawWeight_logarithmic_envelope
  have hs (N : ℕ) := reflectedLog_series_summable
    (fun n => (F10.rawWeight (-(n : ℤ))).toReal) (fun _ => ENNReal.toReal_nonneg)
    hC.le (fun n => (henv n).2) N
  have h := raw_reflected_log_symmetric_limit.add asymmetric_log_generator_limit
  simp only [add_zero] at h
  apply h.congr
  intro N
  rw [← mul_add, ← (hs N).tsum_add (asymmetricLogTerm_summable N)]
  congr 1
  apply tsum_congr
  intro n
  unfold reflectedLog asymmetricLogTerm
  ring

end CriticalFK.F14

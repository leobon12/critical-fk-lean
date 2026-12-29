import CriticalFK.F14RawLogSeries

namespace CriticalFK.F14
open Real Filter
open scoped Topology

lemma lattice_log_nonneg (z : ℤ) : 0 ≤ log (z : ℝ) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [← log_abs]
  apply log_nonneg
  rw [← Int.cast_abs, ← Int.cast_one]
  exact_mod_cast (show (1 : ℤ) ≤ |z| from Int.add_one_le_iff.mpr (abs_pos.mpr hz))

lemma shifted_raw_log_identity {N : ℕ} (hN : 0 < N) (z : ℤ) :
    log ((N : ℝ) + z) = log (N : ℝ) + log (1 + (z : ℝ) / N) -
      if z = -(N : ℤ) then log (N : ℝ) else 0 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  by_cases hz : z = -(N : ℤ)
  · subst z
    simp [hn]
  have hnz : (N : ℝ) + z ≠ 0 := by
    intro h
    have : ((N : ℤ) + z : ℤ) = 0 := by exact_mod_cast h
    apply hz
    omega
  rw [if_neg hz, sub_zero, show 1 + (z : ℝ) / N = ((N : ℝ) + z) / N by field_simp,
    log_div hnz hn]
  ring

lemma raw_shifted_log_summable {N : ℕ} (hN : 0 < N) :
    Summable (fun z : ℤ => (F10.rawWeight z).toReal * log ((N : ℝ) + z)) := by
  have hs := ((F10.rawWeight_real_summable.mul_right (log (N : ℝ))).add
    (raw_log_series_summable N)).sub
    ((hasSum_ite_eq (-(N : ℤ)) ((F10.rawWeight (-(N : ℤ))).toReal * log (N : ℝ))).summable)
  convert! hs using 1
  funext z
  rw [shifted_raw_log_identity hN]
  split_ifs with hz
  · subst z; ring
  · ring

lemma raw_shifted_log_sum {N : ℕ} (hN : 0 < N) :
    (∑' z : ℤ, (F10.rawWeight z).toReal * log ((N : ℝ) + z)) - log (N : ℝ) =
      (∑' z : ℤ, (F10.rawWeight z).toReal * log (1 + (z : ℝ) / N)) -
        (F10.rawWeight (-(N : ℤ))).toReal * log (N : ℝ) := by
  have hc := F10.rawWeight_real_summable.mul_right (log (N : ℝ))
  have hg := raw_log_series_summable N
  have hi := (hasSum_ite_eq (-(N : ℤ)) ((F10.rawWeight (-(N : ℤ))).toReal * log (N : ℝ))).summable
  have he (z : ℤ) : (F10.rawWeight z).toReal * log ((N : ℝ) + z) =
      (F10.rawWeight z).toReal * log (N : ℝ) +
      (F10.rawWeight z).toReal * log (1 + (z : ℝ) / N) -
      (if z = -(N : ℤ) then (F10.rawWeight (-(N : ℤ))).toReal * log (N : ℝ) else 0) := by
    rw [shifted_raw_log_identity hN]
    split_ifs with hz
    · subst z; ring
    · ring
  simp_rw [he]
  rw [(hc.add hg).tsum_sub hi, hc.tsum_add hg, tsum_ite_eq,
    tsum_mul_right, F10.rawWeight_real_sum]
  ring

lemma raw_negative_linear_limit :
    Tendsto (fun N : ℕ => (N : ℝ) * (F10.rawWeight (-(N : ℤ))).toReal)
      atTop (𝓝 0) := by
  have hl : Tendsto (fun N : ℕ => log (N : ℝ) / N) atTop (𝓝 0) :=
    (show Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).comp
        tendsto_natCast_atTop_atTop
  have h := F10.rawWeight_negative_asymptotic_unshifted.mul hl
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hlog : log (N : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < N by omega))).ne'
  field_simp

lemma raw_shifted_log_generator_limit :
    Tendsto (fun N : ℕ => ((N : ℝ) / log N) *
      ((∑' z : ℤ, (F10.rawWeight z).toReal * log ((N : ℝ) + z)) - log (N : ℝ)))
      atTop (𝓝 0) := by
  have h := raw_integer_log_generator_limit.sub raw_negative_linear_limit
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [raw_shifted_log_sum (by omega)]
  have hlog : log (N : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < N by omega))).ne'
  field_simp

end CriticalFK.F14

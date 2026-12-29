import CriticalFK.F10LogScale

namespace CriticalFK.F14
open Real Filter
open scoped Topology

noncomputable def logClock (n : ℕ) : ℝ := (n : ℝ) / log n

lemma logClock_pos {n : ℕ} (hn : 2 ≤ n) : 0 < logClock n := by
  unfold logClock
  exact div_pos (by exact_mod_cast (show 0 < n by omega))
    (log_pos (by exact_mod_cast (show 1 < n by omega)))

lemma logClock_shift (k : ℕ) :
    Tendsto (fun n : ℕ => logClock (n + k) / logClock n) atTop (𝓝 1) := by
  have hr := (tendsto_natCast_div_add_atTop (k : ℝ)).inv₀ (by norm_num)
  have h := hr.div (F10.shifted_log_ratio k) (by norm_num)
  norm_num only [inv_one, div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnk : (n : ℝ) + k ≠ 0 := by positivity
  have hl : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  have hlk : log ((n : ℝ) + k) ≠ 0 := (log_pos (by
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  simp only [Pi.div_apply, logClock, Nat.cast_add]
  field_simp

lemma logClock_unshift (f : ℕ → ℝ) (k : ℕ)
    (h : Tendsto (fun n => logClock n * f (n + k)) atTop (𝓝 0)) :
    Tendsto (fun n => logClock n * f n) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat k).mp
  have hh := (logClock_shift k).mul h
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  field_simp [(logClock_pos hn).ne']

lemma logClock_rescale_shift (f : ℕ → ℝ) (k : ℕ)
    (h : Tendsto (fun n => logClock n * f n) atTop (𝓝 0)) :
    Tendsto (fun n => logClock n * f (n + k)) atTop (𝓝 0) := by
  have hh := ((logClock_shift k).inv₀ (by norm_num)).mul
    (h.comp (tendsto_add_atTop_nat k))
  simp only [inv_one, mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  dsimp only [Function.comp_apply]
  field_simp [(logClock_pos hn).ne', (logClock_pos (show 2 ≤ n + k by omega)).ne']

end CriticalFK.F14

import CriticalFK.F14LogClock
import CriticalFK.F14Definitions

namespace CriticalFK.F14
open Real Filter
open scoped Topology

lemma logClock_ge_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ logClock p := by
  have hlog : 0 < log (p : ℝ) := log_pos (by exact_mod_cast (show 1 < p by omega))
  apply (le_div_iff₀ hlog).mpr
  simpa using (log_le_sub_one_of_pos (by exact_mod_cast (show 0 < p by omega))).trans
    (by linarith : (p : ℝ) - 1 ≤ p)

lemma logClock_band {p s : ℕ} (hp : 4 ≤ p) (hs : InBand p s) :
    logClock p ≤ 4 * logClock s := by
  have hs2 : 2 ≤ s := by rcases hs with ⟨h, _⟩; omega
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  have hspos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hps : (p : ℝ) ≤ 2 * s := by exact_mod_cast hs.1
  have hsp : (s : ℝ) ≤ 2 * p := by exact_mod_cast hs.2
  have hlp : 0 < log (p : ℝ) := log_pos (by linarith)
  have hls : 0 < log (s : ℝ) := log_pos (by exact_mod_cast (show 1 < s by omega))
  have hl : log (s : ℝ) ≤ 2 * log (p : ℝ) := by
    calc
      _ ≤ log ((p : ℝ) ^ 2) := log_le_log hspos (by nlinarith)
      _ = _ := by rw [log_pow]; norm_num
  unfold logClock
  rw [← mul_div_assoc, div_le_div_iff₀ hlp hls]
  nlinarith [mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ p by positivity)]

lemma segmentBudget_clock_bound {p : ℕ} (hp : 2 ≤ p) :
    (segmentBudget p : ℝ) ≤ (1 + π ^ 2 / 2) * logClock p := by
  have ht : 0 ≤ timeUnit p := by
    change 0 ≤ (π ^ 2 / 2) * p / log p
    exact div_nonneg (by positivity)
      (log_nonneg (by exact_mod_cast (show 1 ≤ p by omega)))
  have he : timeUnit p = (π ^ 2 / 2) * logClock p := by simp [timeUnit, logClock, mul_div_assoc]
  rw [segmentBudget, Nat.cast_max, Nat.cast_one]
  apply max_le
  · nlinarith [logClock_ge_one hp, sq_nonneg π]
  · have h : (⌊timeUnit p⌋₊ : ℝ) ≤ (π ^ 2 / 2) * logClock p := (Nat.floor_le ht).trans_eq he
    nlinarith [logClock_ge_one hp]

lemma logClock_band_small (f : ℕ → ℝ)
    (hf : Tendsto (fun s => logClock s * f s) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ s, InBand p s → |f s| ≤ ε / logClock p := by
  have hsmall := (tendsto_order.mp hf.abs).2 (ε / 4) (by simpa using (show (0 : ℝ) < ε / 4 by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  filter_upwards [eventually_ge_atTop (max 4 (2 * N))] with p hp s hs
  have hp4 : 4 ≤ p := le_trans (le_max_left _ _) hp
  have hs2 : 2 ≤ s := by have := hs.1; omega
  have hsN : N ≤ s := by have := hs.1; have := le_trans (le_max_right _ _) hp; omega
  have hh := (hN s hsN).le
  rw [abs_mul, abs_of_pos (logClock_pos hs2)] at hh
  apply (le_div_iff₀ (logClock_pos (by omega))).mpr
  have hb := mul_le_mul_of_nonneg_right (logClock_band hp4 hs) (abs_nonneg (f s))
  nlinarith

end CriticalFK.F14

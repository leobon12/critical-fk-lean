import CriticalFK.F14BumpClock
import CriticalFK.F14TutteBridge

namespace CriticalFK.F14
open Real Filter
open scoped Topology

lemma criticalF_band_lower : ∀ᶠ p : ℕ in atTop, ∀ n : ℕ,
    p ≤ 4 * n → n ≤ 2 * p →
    log (p : ℝ) / (2 * π ^ 2 * (p : ℝ) ^ 2) ≤ criticalF n := by
  have hh : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < criticalF n / logProfile n :=
    criticalF_asymptotic.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hh
  filter_upwards [eventually_ge_atTop (max 16 (4 * N))] with p hp n hn hnp
  have hp16 : 16 ≤ p := (le_max_left _ _).trans hp
  have hn4 : 4 ≤ n := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hpnr : (p : ℝ) ≤ 4 * n := by exact_mod_cast hn
  have hnpr : (n : ℝ) ≤ 2 * p := by exact_mod_cast hnp
  have hfn : logProfile n / 2 ≤ criticalF n := by
    have h := (lt_div_iff₀ (logProfile_pos (by linarith : (1 : ℝ) < n))).mp
      (hN n (by have := (le_max_right _ _).trans hp; omega))
    linarith
  have hl : log (p : ℝ) ≤ 2 * log n := by
    calc
      _ ≤ log ((n : ℝ) ^ 2) := log_le_log hp0 (by nlinarith)
      _ = _ := by rw [log_pow]; norm_num
  have hln : 0 ≤ log (n : ℝ) := log_nonneg (by linarith)
  apply le_trans _ hfn
  unfold logProfile
  have hpi : 0 < π ^ 2 := sq_pos_of_pos pi_pos
  have hdenp : 0 < 2 * π ^ 2 * (p : ℝ) ^ 2 := by positivity
  have hdenn : 0 < π ^ 2 * (n : ℝ) ^ 2 := by positivity
  have he : 8 * log (n : ℝ) / (π ^ 2 * (n : ℝ) ^ 2) / 2 =
      4 * log n / (π ^ 2 * (n : ℝ) ^ 2) := by ring
  rw [he, div_le_div_iff₀ hdenp hdenn]
  have hnsq : (n : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ 2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hl (mul_nonneg hpi.le (sq_nonneg (n : ℝ)))
  have hm' := mul_le_mul_of_nonneg_left hnsq (show 0 ≤ 2 * log (n : ℝ) * π ^ 2 by positivity)
  nlinarith

end CriticalFK.F14

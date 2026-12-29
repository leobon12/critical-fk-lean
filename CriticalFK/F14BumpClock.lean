import CriticalFK.F14RawBump
import CriticalFK.F14ClockBand

namespace CriticalFK.F14
open Real

lemma log_nat_ge_one {p : ℕ} (hp : 4 ≤ p) : 1 ≤ log (p : ℝ) := by
  have htwo := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have hfour : (1 : ℝ) ≤ log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num at htwo ⊢
    linarith
  exact hfour.trans (log_le_log (by norm_num) (by exact_mod_cast hp))

lemma bump_error_clock_bound {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ j : ℕ, criticalF j * ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ A * log ((j : ℝ) + 2))
    {p : ℕ} (hp : 32 ≤ p) :
    (∑' k, criticalF (k + p / 8)) / 2 + 8 / (p : ℝ) +
      16 / (p : ℝ) ^ 2 * (A * (p / 8 : ℕ) * log ((p / 8 : ℕ) + 2) / 2 + 1) ≤
      (24 * A + 24) / logClock p := by
  let N := p / 8
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hl := log_nat_ge_one (show 4 ≤ p by omega)
  have hn0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hnp : (N : ℝ) + 2 ≤ p := by exact_mod_cast (show N + 2 ≤ p by dsimp [N]; omega)
  have hpn : (p : ℝ) ≤ 8 * ((N : ℝ) + 1) := by
    exact_mod_cast (show p ≤ 8 * (N + 1) by dsimp [N]; omega)
  have hlogN : log ((N : ℝ) + 1) ≤ log p := log_le_log hn0 (by linarith)
  have hlogN2 : log ((N : ℝ) + 2) ≤ log p := log_le_log (by positivity) hnp
  have htail : (∑' k, criticalF (k + N)) / 2 ≤ 16 * A * log p / p := by
    have ht := criticalF_mixing_tail_bound hA hb N hN
    have hrat : (log ((N : ℝ) + 1) + 1) / ((N : ℝ) + 1) ≤ 16 * log p / p := by
      rw [div_le_div_iff₀ hn0 hp0]
      have hm := mul_le_mul_of_nonneg_right hpn (show 0 ≤ 2 * log (p : ℝ) by linarith)
      nlinarith
    have hm := mul_le_mul_of_nonneg_left hrat hA
    linear_combination ht / 2 + hm
  have hvar : 16 / (p : ℝ) ^ 2 * (A * N * log ((N : ℝ) + 2) / 2 + 1) ≤
      (8 * A + 16) * log p / p := by
    have hnl : (N : ℝ) * log ((N : ℝ) + 2) ≤ (p : ℝ) * log p := by
      apply mul_le_mul (by linarith : (N : ℝ) ≤ p) hlogN2 (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])) hp0.le
    have hm := mul_le_mul_of_nonneg_left hnl hA
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hpl : 1 ≤ (p : ℝ) * log p := by nlinarith
    apply (le_div_iff₀ hp0).mpr
    have he : (16 / (p : ℝ) ^ 2 * (A * N * log ((N : ℝ) + 2) / 2 + 1)) * p =
        (8 * (A * N * log ((N : ℝ) + 2)) + 16) / p := by field_simp; ring
    rw [he]
    apply (div_le_iff₀ hp0).mpr
    nlinarith
  have he : (24 * A + 24) / logClock p = (24 * A + 24) * log p / p := by
    unfold logClock
    field_simp
  rw [he]
  change (∑' k, criticalF (k + N)) / 2 + 8 / (p : ℝ) + _ ≤ _
  have heigh : 8 / (p : ℝ) ≤ 8 * log p / p := div_le_div_of_nonneg_right (by linarith) hp0.le
  linear_combination htail + heigh + hvar

lemma raw_bump_clock_lower {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ j : ℕ, criticalF j * ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ A * log ((j : ℝ) + 2))
    {p : ℕ} (hp : 32 ≤ p) (x : ℝ) :
    perimeterBump p x ≤ (∑ j ∈ Finset.range (p / 8),
      rawPairTest j (fun z => perimeterBump p (x + z))) + (24 * A + 24) / logClock p := by
  have h := raw_bump_truncated_lower hA hb (show 0 < p by omega) (p / 8) x
  have he := bump_error_clock_bound hA hb hp
  linarith

end CriticalFK.F14

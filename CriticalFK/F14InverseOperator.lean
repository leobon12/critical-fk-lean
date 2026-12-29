import CriticalFK.F14PowerOperators
import CriticalFK.F14InverseTail
import CriticalFK.F14StoppedPowers
import CriticalFK.F10BarrierSuperharmonic

namespace CriticalFK.F14
open Real Filter
open scoped ENNReal Topology

lemma shifted_log_rate_le {s : ℕ} (hs : 2 ≤ s) :
    (log ((s : ℝ) + 1) + 1) / ((s : ℝ) + 1) ≤ 5 / logClock s := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by positivity
  have hl : 0 < log (s : ℝ) := log_pos (by linarith)
  have hinv : (s : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hs0 (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hhalf : (1 / 2 : ℝ) ≤ log (s : ℝ) := by
    linarith [one_sub_inv_le_log_of_pos hs0]
  have hlog : log ((s : ℝ) + 1) ≤ log (s : ℝ) + 1 := by
    have h := log_le_sub_one_of_pos (show 0 < ((s : ℝ) + 1) / s by positivity)
    rw [log_div (by positivity) hs0.ne'] at h
    have he : ((s : ℝ) + 1) / s - 1 = (s : ℝ)⁻¹ := by field_simp; ring
    rw [he] at h
    linarith
  have hr : 5 / logClock s = 5 * log (s : ℝ) / s := by
    unfold logClock
    field_simp
  rw [hr, div_le_div_iff₀ (by positivity) hs0]
  nlinarith

lemma inverse_quarter_offspring_bound {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ j : ℕ, criticalF j * ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ A * log ((j : ℝ) + 2))
    (n : ℕ) (hn : 1 ≤ n) :
    (4 : ℝ≥0∞)⁻¹ * (∑' k, normalizedPartition (n + k) *
      ∑' j, (F10.nbKernel k j : ℝ≥0∞) * natPowerWeight (-(1 / 4 : ℝ)) j) ≤
      ENNReal.ofReal (6 * A * ((log ((n : ℝ) + 2) + 1) / ((n : ℝ) + 2))) *
        natPowerWeight (-(1 / 4 : ℝ)) (n + 1) := by
  have he : (∑' k, normalizedPartition (n + k) * natPowerWeight (-(1 / 4 : ℝ)) k) =
      ENNReal.ofReal (∑' k, criticalF (n + k) * ((k : ℝ) + 1) ^ (-(1 / 4 : ℝ))) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by have := criticalF_pos partition_finite (n + k); positivity)
      (inverse_power_tail_summable n (by norm_num : (0 : ℝ) ≤ 1 / 4))]
    apply tsum_congr
    intro k
    rw [ENNReal.ofReal_mul (criticalF_pos partition_finite _).le]
    rfl
  calc
    _ ≤ (4 : ℝ≥0∞)⁻¹ * (∑' k, normalizedPartition (n + k) *
        (3 * natPowerWeight (-(1 / 4 : ℝ)) k)) := by
      exact mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum fun k =>
        mul_le_mul_of_nonneg_left (nb_negative_power_ennreal k (by norm_num) (by norm_num)) zero_le) zero_le
    _ = (4 : ℝ≥0∞)⁻¹ * 3 * ENNReal.ofReal
        (∑' k, criticalF (n + k) * ((k : ℝ) + 1) ^ (-(1 / 4 : ℝ))) := by
      simp_rw [mul_left_comm (normalizedPartition _), ENNReal.tsum_mul_left]
      rw [he, mul_assoc]
    _ ≤ (4 : ℝ≥0∞)⁻¹ * 3 * ENNReal.ofReal
        (8 * A * ((log ((n : ℝ) + 2) + 1) / ((n : ℝ) + 2)) *
          ((n : ℝ) + 2) ^ (-(1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (inverse_quarter_tail_bound hA hb n hn)) zero_le
    _ = _ := by
      rw [show (4 : ℝ≥0∞)⁻¹ * 3 = ENNReal.ofReal (3 / 4 : ℝ) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
          norm_num only [ENNReal.ofReal_ofNat]
          rw [div_eq_mul_inv, mul_comm],
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 4), natPowerWeight,
        ← ENNReal.ofReal_mul (by have := log_nonneg (show 1 ≤ (n : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) n]); positivity)]
      congr 1
      push_cast
      ring

lemma inverse_quarter_operator_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℕ in atTop,
      (∑' a, pointedStepCoefficient s a (natPowerWeight (-(1 / 4 : ℝ)))) ≤
        ENNReal.ofReal (1 + B / logClock s) * natPowerWeight (-(1 / 4 : ℝ)) s := by
  obtain ⟨A, hA, hb⟩ := criticalF_global_log_bound criticalF_asymptotic
  obtain ⟨S, hS, hsuper⟩ := F10.eventual_recordBarrier_superharmonic (1 / 4)
    (by norm_num) (by norm_num)
  refine ⟨30 * A, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 S.toNat)] with s hs
  have hs2 : 2 ≤ s := (le_max_left _ _).trans hs
  have hsS : S ≤ (s : ℤ) := by
    have h := (le_max_right 2 S.toNat).trans hs
    omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have hn : 1 ≤ n := by omega
  rw [pointed_operator_killed]
  have hk := hsuper (n + 1 : ℕ) hsS
  simp_rw [← killedNatTest_inverse_power, killedNatTest_nat] at hk
  have hoff := inverse_quarter_offspring_bound hA.le hb n hn
  have hrate : 6 * A * ((log ((n : ℝ) + 2) + 1) / ((n : ℝ) + 2)) ≤
      30 * A / logClock (n + 1) := by
    have h := mul_le_mul_of_nonneg_left (shifted_log_rate_le hs2) (show 0 ≤ 6 * A by positivity)
    calc
      _ ≤ 6 * A * (5 / logClock (n + 1)) := by
        simpa only [Nat.cast_succ, add_assoc, one_add_one_eq_two] using h
      _ = _ := by ring
  have hδ : 0 ≤ 30 * A / logClock (n + 1) := by have := logClock_pos hs2; positivity
  calc
    _ ≤ natPowerWeight (-(1 / 4 : ℝ)) (n + 1) +
        ENNReal.ofReal (30 * A / logClock (n + 1)) * natPowerWeight (-(1 / 4 : ℝ)) (n + 1) :=
      add_le_add hk (hoff.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hrate) zero_le))
    _ = _ := by rw [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) hδ, ENNReal.ofReal_one, add_mul, one_mul]

lemma pointed_inverse_quarter_moment :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ p : ℕ in atTop,
      (∑' q, pointedSpineKernel p q * natPowerWeight (-(1 / 4 : ℝ)) q) ≤
        C * natPowerWeight (-(1 / 4 : ℝ)) p := by
  obtain ⟨B, hB, hb⟩ := inverse_quarter_operator_bound
  exact ⟨_, ENNReal.ofReal_lt_top, pointed_test_bound_of_clock _ hB hb⟩

end CriticalFK.F14

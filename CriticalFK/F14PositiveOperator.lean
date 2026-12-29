import CriticalFK.F14PositiveRawBound
import CriticalFK.F14InverseOperator

namespace CriticalFK.F14
open Real Filter
open scoped ENNReal Topology

lemma positive_quarter_tail_summable (n : ℕ) :
    Summable (fun k => criticalF (n + k) * ((k : ℝ) + 1) ^ (1 / 4 : ℝ)) := by
  apply Summable.of_nonneg_of_le (fun k => by have := criticalF_pos partition_finite (n + k); positivity)
    _ (criticalF_quarter_weight_summable n)
  intro k
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num))
    (criticalF_pos partition_finite _).le

lemma positive_quarter_rate {A : ℝ} (hA : 0 ≤ A) {s : ℕ} (hs : 2 ≤ s) :
    (3 / 2 : ℝ) * A * ((4 / 3 : ℝ) * log s + 8) * (s : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      (36 * A / logClock s) * ((s : ℝ) + 1) ^ (1 / 4 : ℝ) := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by positivity
  have hl : 0 < log (s : ℝ) := log_pos (by linarith)
  have hinv : (s : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hs0 (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hhalf : (1 / 2 : ℝ) ≤ log (s : ℝ) := by
    linarith [one_sub_inv_le_log_of_pos hs0]
  have he : (s : ℝ) ^ (-(3 / 4 : ℝ)) = (s : ℝ) ^ (1 / 4 : ℝ) / s := by
    rw [show -(3 / 4 : ℝ) = (1 / 4 : ℝ) - 1 by ring, rpow_sub_one hs0.ne']
  have hr : 36 * A / logClock s = 36 * A * log s / s := by
    unfold logClock
    field_simp
  rw [he, hr]
  calc
    _ = ((3 / 2 : ℝ) * A * ((4 / 3 : ℝ) * log s + 8) / s) * (s : ℝ) ^ (1 / 4 : ℝ) := by ring
    _ ≤ (36 * A * log s / s) * ((s : ℝ) + 1) ^ (1 / 4 : ℝ) := by
      apply mul_le_mul _ (rpow_le_rpow hs0.le (by linarith) (by norm_num)) (rpow_nonneg hs0.le _) (by positivity)
      apply div_le_div_of_nonneg_right _ hs0.le
      nlinarith [mul_le_mul_of_nonneg_left hhalf hA]

lemma positive_quarter_offspring_bound {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ j : ℕ, criticalF j * ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ A * log ((j : ℝ) + 2))
    (n : ℕ) (hn : 1 ≤ n) :
    (4 : ℝ≥0∞)⁻¹ * (∑' k, normalizedPartition (n + k) *
      ∑' j, (F10.nbKernel k j : ℝ≥0∞) * natPowerWeight (1 / 4 : ℝ) j) ≤
      ENNReal.ofReal (36 * A / logClock (n + 1)) * natPowerWeight (1 / 4 : ℝ) (n + 1) := by
  have he : (∑' k, normalizedPartition (n + k) * natPowerWeight (1 / 4 : ℝ) k) =
      ENNReal.ofReal (∑' k, criticalF (n + k) * ((k : ℝ) + 1) ^ (1 / 4 : ℝ)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by have := criticalF_pos partition_finite (n + k); positivity)
      (positive_quarter_tail_summable n)]
    apply tsum_congr
    intro k
    rw [ENNReal.ofReal_mul (criticalF_pos partition_finite _).le]
    rfl
  calc
    _ ≤ (4 : ℝ≥0∞)⁻¹ * (∑' k, normalizedPartition (n + k) *
        (3 * natPowerWeight (1 / 4 : ℝ) k)) := by
      exact mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum fun k =>
        mul_le_mul_of_nonneg_left (nb_positive_power_ennreal k (by norm_num) (by norm_num)) zero_le) zero_le
    _ = (4 : ℝ≥0∞)⁻¹ * 3 * ENNReal.ofReal
        (∑' k, criticalF (n + k) * ((k : ℝ) + 1) ^ (1 / 4 : ℝ)) := by
      simp_rw [mul_left_comm (normalizedPartition _), ENNReal.tsum_mul_left]
      rw [he, mul_assoc]
    _ ≤ (4 : ℝ≥0∞)⁻¹ * 3 * ENNReal.ofReal
        (2 * A * (((4 / 3 : ℝ) * log (n + 1) + 8) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)))) :=
      mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (positive_quarter_tail_bound hA hb n)) zero_le
    _ ≤ _ := by
      rw [show (4 : ℝ≥0∞)⁻¹ * 3 = ENNReal.ofReal (3 / 4 : ℝ) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
          norm_num only [ENNReal.ofReal_ofNat]
          rw [div_eq_mul_inv, mul_comm],
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 4), natPowerWeight,
        ← ENNReal.ofReal_mul (by have := logClock_pos (show 2 ≤ n + 1 by omega); positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h := positive_quarter_rate hA (show 2 ≤ n + 1 by omega)
      calc
        _ = (3 / 2 : ℝ) * A * ((4 / 3 : ℝ) * log (n + 1 : ℕ) + 8) *
            ((n + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by push_cast; ring
        _ ≤ _ := h

lemma positive_quarter_operator_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℕ in atTop,
      (∑' a, pointedStepCoefficient s a (natPowerWeight (1 / 4 : ℝ))) ≤
        ENNReal.ofReal (1 + B / logClock s) * natPowerWeight (1 / 4 : ℝ) s := by
  obtain ⟨A, hA, hb⟩ := criticalF_global_log_bound criticalF_asymptotic
  obtain ⟨C, hC, hc⟩ := F10.rawWeight_logarithmic_envelope
  let K := 128 * C + F10.rawDriftBound
  have hK : 0 ≤ K := by dsimp [K]; have := F10.rawDriftBound_pos; positivity
  refine ⟨5 * K + 36 * A, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with s hs
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [pointed_operator_killed]
  have hr := positive_killed_raw_bound hC.le (fun n => (hc n).2) (n + 1)
  have hoff := positive_quarter_offspring_bound hA.le hb n (by omega)
  have hrate : (128 * C + F10.rawDriftBound) *
      (log ((n + 1 : ℕ) + 1 : ℝ) + 1) / ((n + 1 : ℕ) + 1 : ℝ) ≤ 5 * K / logClock (n + 1) := by
    have h := mul_le_mul_of_nonneg_left (shifted_log_rate_le hs) hK
    calc
      _ = K * ((log ((n + 1 : ℕ) + 1 : ℝ) + 1) / ((n + 1 : ℕ) + 1 : ℝ)) := by dsimp [K]; ring
      _ ≤ K * (5 / logClock (n + 1)) := h
      _ = _ := by ring
  have hδ₁ : 0 ≤ 5 * K / logClock (n + 1) := by have := logClock_pos hs; positivity
  have hδ₂ : 0 ≤ 36 * A / logClock (n + 1) := by have := logClock_pos hs; positivity
  calc
    _ ≤ ENNReal.ofReal (1 + 5 * K / logClock (n + 1)) * natPowerWeight (1 / 4 : ℝ) (n + 1) +
        ENNReal.ofReal (36 * A / logClock (n + 1)) * natPowerWeight (1 / 4 : ℝ) (n + 1) :=
      add_le_add (hr.trans (mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (by linarith)) zero_le)) hoff
    _ = _ := by
      rw [← add_mul, ← ENNReal.ofReal_add (by linarith : 0 ≤ 1 + 5 * K / logClock (n + 1)) hδ₂]
      congr 2
      ring

lemma pointed_positive_quarter_moment :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ p : ℕ in atTop,
      (∑' q, pointedSpineKernel p q * natPowerWeight (1 / 4 : ℝ) q) ≤
        C * natPowerWeight (1 / 4 : ℝ) p := by
  obtain ⟨B, hB, hb⟩ := positive_quarter_operator_bound
  exact ⟨_, ENNReal.ofReal_lt_top, pointed_test_bound_of_clock _ hB hb⟩

end CriticalFK.F14

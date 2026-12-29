import CriticalFK.F14PowerSums
import CriticalFK.F14TailError

namespace CriticalFK.F14
open Real

lemma criticalF_shift_majorant {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ j : ℕ, criticalF j * ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ A * log ((j : ℝ) + 2))
    (n k : ℕ) : criticalF (n + k) ≤ 2 * A * (log ((n : ℝ) + 2) / ((n : ℝ) + 2) ^ 2) := by
  apply (criticalF_log_majorant hb (n + k)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply log_div_square_antitone
  · change 2 ≤ (n : ℝ) + 2; linarith [Nat.cast_nonneg (α := ℝ) n]
  · change 2 ≤ ((n + k : ℕ) : ℝ) + 2; linarith [Nat.cast_nonneg (α := ℝ) (n + k)]
  · push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]

lemma inverse_power_tail_summable (n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    Summable (fun k => criticalF (n + k) * ((k : ℝ) + 1) ^ (-θ)) := by
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (criticalF_pos partition_finite _).le
    (rpow_nonneg (by positivity) _)) _
    (criticalF_hasSum.summable.comp_injective (add_right_injective n))
  intro k
  apply mul_le_of_le_one_right (criticalF_pos partition_finite _).le
  exact rpow_le_one_of_one_le_of_nonpos (by have := Nat.cast_nonneg (α := ℝ) k; linarith) (by linarith)

lemma inverse_quarter_tail_bound {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ j : ℕ, criticalF j * ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ A * log ((j : ℝ) + 2))
    (n : ℕ) (hn : 1 ≤ n) :
    (∑' k, criticalF (n + k) * ((k : ℝ) + 1) ^ (-(1 / 4 : ℝ))) ≤
      8 * A * ((log ((n : ℝ) + 2) + 1) / ((n : ℝ) + 2)) * ((n : ℝ) + 2) ^ (-(1 / 4 : ℝ)) := by
  let N := n + 2
  have hN : (0 : ℝ) < N := by dsimp [N]; positivity
  have hlog : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by dsimp [N]; omega))
  have hf := inverse_power_tail_summable n (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have hs := criticalF_hasSum.summable.comp_injective (add_right_injective n)
  dsimp only [Function.comp_def] at hs
  have hhead : (∑ k ∈ Finset.range N, criticalF (n + k) * ((k : ℝ) + 1) ^ (-(1 / 4 : ℝ))) ≤
      (8 / 3 : ℝ) * A * (log (N : ℝ) / N) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc
      _ ≤ (2 * A * (log (N : ℝ) / (N : ℝ) ^ 2)) *
          ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_right (by simpa [N, Nat.cast_add] using criticalF_shift_majorant hA hb n k)
          (rpow_nonneg (by positivity) _)
      _ ≤ (2 * A * (log (N : ℝ) / (N : ℝ) ^ 2)) * ((N : ℝ) ^ (1 - 1 / 4 : ℝ) / (1 - 1 / 4)) :=
        mul_le_mul_of_nonneg_left (finite_inverse_power_sum (by norm_num) (by norm_num) N) (by positivity)
      _ = _ := by
        have he : (N : ℝ) ^ (1 - 1 / 4 : ℝ) = (N : ℝ) ^ (-(1 / 4 : ℝ)) * N := by
          rw [← rpow_add_one hN.ne']; norm_num
        rw [he]
        field_simp
        <;> ring
  have htail : (∑' k, criticalF (n + (k + N)) * ((k + N : ℕ) + 1 : ℝ) ^ (-(1 / 4 : ℝ))) ≤
      4 * A * ((log (N : ℝ) + 1) / N) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hpow (k : ℕ) : ((k + N : ℕ) + 1 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      apply rpow_le_rpow_of_nonpos hN _ (by norm_num)
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      _ ≤ (∑' k, criticalF (n + (k + N))) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← tsum_mul_right]
        apply Summable.tsum_le_tsum _ (hf.comp_injective (add_left_injective N))
          ((hs.comp_injective (add_left_injective N)).mul_right _)
        intro k
        exact mul_le_mul_of_nonneg_left (hpow k) (criticalF_pos partition_finite _).le
      _ ≤ (∑' k, criticalF (n + k)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hN.le _)
        rw [← hs.sum_add_tsum_nat_add N]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => (criticalF_pos partition_finite _).le)
      _ ≤ (2 * A * ((log ((n : ℝ) + 1) + 1) / ((n : ℝ) + 1))) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hN.le _)
        simpa only [Nat.add_comm] using criticalF_mixing_tail_bound hA hb n hn
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hN.le _)
        have hl : log ((n : ℝ) + 1) ≤ log (N : ℝ) := log_le_log (by positivity) (by dsimp [N]; push_cast; linarith)
        have hNle : (N : ℝ) ≤ 2 * ((n : ℝ) + 1) := by dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hN]
        nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * A * N by positivity),
          mul_le_mul_of_nonneg_left hNle (show 0 ≤ 2 * A * (log (N : ℝ) + 1) by positivity)]
  rw [← hf.sum_add_tsum_nat_add N]
  have hNcast : (N : ℝ) = (n : ℝ) + 2 := by simp [N]
  rw [← hNcast]
  apply (add_le_add hhead htail).trans
  calc
    _ = ((8 / 3 : ℝ) * log N + 4 * (log N + 1)) *
        (A / N * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
    _ ≤ (8 * (log N + 1)) * (A / N * (N : ℝ) ^ (-(1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by ring

end CriticalFK.F14

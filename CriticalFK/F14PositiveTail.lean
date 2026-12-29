import CriticalFK.F14PowerSums
import CriticalFK.F14TutteBridge
import CriticalFK.F14RawTailBounds

namespace CriticalFK.F14
open Real Filter

lemma quarter_weight_identity {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 4 : ℝ) / x ^ 2 = x ^ (-(7 / 4 : ℝ)) := by
  rw [← rpow_two, ← rpow_sub hx]
  norm_num

lemma log_square_quarter_envelope (f : ℕ → ℝ) {C : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, (n : ℝ) ^ 2 * f n ≤ C * log ((n : ℝ) + 2))
    {n : ℕ} (hn : 1 ≤ n) :
    f n * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) ≤
      8 * C * (log ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(7 / 4 : ℝ))) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < (n : ℝ) + 1 := by positivity
  have hl : log ((n : ℝ) + 2) ≤ 2 * log ((n : ℝ) + 1) := by
    rw [show (2 : ℝ) * log ((n : ℝ) + 1) = log (((n : ℝ) + 1) ^ 2) by
      simpa using (log_pow ((n : ℝ) + 1) 2).symm]
    exact log_le_log (by positivity) (by nlinarith)
  have hb' : f n ≤ 8 * C * log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hx)]
    have hpoly : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    nlinarith [hb n, mul_le_mul_of_nonneg_left hpoly (hf n),
      mul_le_mul_of_nonneg_left hl hC]
  apply (mul_le_mul_of_nonneg_right hb' (rpow_nonneg hx.le _)).trans_eq
  rw [show 8 * C * log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 *
      ((n : ℝ) + 1) ^ (1 / 4 : ℝ) =
      8 * C * log ((n : ℝ) + 1) *
        (((n : ℝ) + 1) ^ (1 / 4 : ℝ) / ((n : ℝ) + 1) ^ 2) by ring,
    quarter_weight_identity hx]
  ring

lemma log_square_quarter_summable (f : ℕ → ℝ) {C : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, (n : ℝ) ^ 2 * f n ≤ C * log ((n : ℝ) + 2)) :
    Summable (fun n => f n * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) := by
  apply Summable.of_norm_bounded_eventually_nat ((log_quarter_tail_summable 0).mul_left (8 * C))
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf n)
    (rpow_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) (1 / 4 : ℝ)))]
  simpa only [Nat.add_zero, Nat.cast_add, Nat.cast_one] using log_square_quarter_envelope f hf hC hb hn

lemma log_square_quarter_tail (f : ℕ → ℝ) {C : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, (n : ℝ) ^ 2 * f n ≤ C * log ((n : ℝ) + 2))
    (N : ℕ) (hN : 0 < N) :
    (∑' k, f (k + N) * ((k + N : ℕ) + 1 : ℝ) ^ (1 / 4 : ℝ)) ≤
      8 * C * (((4 / 3 : ℝ) * log N + 8) * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by
  have hs : Summable (fun k : ℕ => f (k + N) * ((k + N : ℕ) + 1 : ℝ) ^ (1 / 4 : ℝ)) :=
    (log_square_quarter_summable f hf hC hb).comp_injective (add_left_injective N)
  have hm : Summable (fun k : ℕ => 8 * C * (log ((k + N : ℕ) + 1 : ℝ) *
      ((k + N : ℕ) + 1 : ℝ) ^ (-(7 / 4 : ℝ)))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (log_quarter_tail_summable N).mul_left (8 * C)
  have h := hs.tsum_le_tsum (fun k => log_square_quarter_envelope f hf hC hb
    (show 1 ≤ k + N by omega)) hm
  rw [tsum_mul_left] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Nat.cast_add, Nat.cast_one] using log_quarter_tail_bound N hN

lemma criticalF_quarter_weight_summable (n : ℕ) :
    Summable (fun k => criticalF (n + k) * ((n + k : ℕ) + 2 : ℝ) ^ (1 / 4 : ℝ)) := by
  obtain ⟨A, hA, hb⟩ := criticalF_global_log_bound criticalF_asymptotic
  apply Summable.of_nonneg_of_le (fun k => by have := criticalF_pos partition_finite (n + k); positivity)
    _ ((log_quarter_tail_summable (n + 1)).mul_left (2 * A))
  intro k
  have hx : (0 : ℝ) < (n + k : ℕ) + 2 := by positivity
  have h := mul_le_mul_of_nonneg_right (criticalF_log_majorant hb (n + k)) (rpow_nonneg hx.le (1 / 4 : ℝ))
  apply h.trans_eq
  rw [show 2 * A * (log (((n + k : ℕ) : ℝ) + 2) / (((n + k : ℕ) : ℝ) + 2) ^ 2) *
      (((n + k : ℕ) : ℝ) + 2) ^ (1 / 4 : ℝ) =
      2 * A * log (((n + k : ℕ) : ℝ) + 2) *
        ((((n + k : ℕ) : ℝ) + 2) ^ (1 / 4 : ℝ) / (((n + k : ℕ) : ℝ) + 2) ^ 2) by ring,
    quarter_weight_identity hx]
  have he : ((n + k : ℕ) : ℝ) + 2 = ((k + (n + 1) + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [he]
  ring

lemma positive_quarter_tail_bound {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ j : ℕ, criticalF j * ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ A * log ((j : ℝ) + 2))
    (n : ℕ) :
    (∑' k, criticalF (n + k) * ((k : ℝ) + 1) ^ (1 / 4 : ℝ)) ≤
      2 * A * (((4 / 3 : ℝ) * log (n + 1) + 8) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) := by
  have hs : Summable (fun k => criticalF (n + k) * ((k : ℝ) + 1) ^ (1 / 4 : ℝ)) := by
    apply Summable.of_nonneg_of_le (fun k => by have := criticalF_pos partition_finite (n + k); positivity)
      _ (criticalF_quarter_weight_summable n)
    intro k
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num))
      (criticalF_pos partition_finite _).le
  calc
    _ ≤ 2 * A * (∑' k, log ((k + (n + 1) + 1 : ℕ) : ℝ) *
        ((k + (n + 1) + 1 : ℕ) : ℝ) ^ (-(7 / 4 : ℝ))) := by
      rw [← tsum_mul_left]
      apply hs.tsum_le_tsum _ ((log_quarter_tail_summable (n + 1)).mul_left (2 * A))
      intro k
      have hx : (0 : ℝ) < (n + k : ℕ) + 2 := by positivity
      have hp := rpow_le_rpow (show (0 : ℝ) ≤ k + 1 by positivity)
        (show (k : ℝ) + 1 ≤ (n + k : ℕ) + 2 by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      apply (mul_le_mul (criticalF_log_majorant hb (n + k)) hp (by positivity)
        (by have := log_nonneg (show (1 : ℝ) ≤ (n + k : ℕ) + 2 by
          have := Nat.cast_nonneg (α := ℝ) (n + k); linarith); positivity)).trans_eq
      rw [show 2 * A * (log (((n + k : ℕ) : ℝ) + 2) / (((n + k : ℕ) : ℝ) + 2) ^ 2) *
          (((n + k : ℕ) : ℝ) + 2) ^ (1 / 4 : ℝ) =
          2 * A * log (((n + k : ℕ) : ℝ) + 2) *
            ((((n + k : ℕ) : ℝ) + 2) ^ (1 / 4 : ℝ) / (((n + k : ℕ) : ℝ) + 2) ^ 2) by ring,
        quarter_weight_identity hx]
      have he : ((n + k : ℕ) : ℝ) + 2 = ((k + (n + 1) + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [he]
      ring
    _ ≤ _ := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        mul_le_mul_of_nonneg_left (log_quarter_tail_bound (n + 1) (by omega)) (show 0 ≤ 2 * A by positivity)

end CriticalFK.F14

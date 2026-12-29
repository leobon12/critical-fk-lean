import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.PSeries

namespace CriticalFK.F14
open Real MeasureTheory Set

lemma shifted_rpow_tail (a : ℝ) (ha : a < -1) (N : ℕ) (hN : 0 < N) :
    (∑' k : ℕ, ((k + N + 1 : ℕ) : ℝ) ^ a) ≤ -(N : ℝ) ^ (a + 1) / (a + 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hi := integrableOn_Ioi_rpow_of_lt ha hN0
  have hm : AntitoneOn (fun x : ℝ => x ^ a) (Ici (N : ℝ)) := by
    intro x hx y hy hxy
    exact rpow_le_rpow_of_nonpos (hN0.trans_le hx) hxy (by linarith)
  have h := hm.tsum_comp_add_le_integral N hi (fun x hx => rpow_nonneg (by have := hx.out; linarith) _)
  rw [integral_Ioi_rpow_of_lt ha hN0] at h
  exact h

lemma finite_inverse_power_sum {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (-θ)) ≤ (n : ℝ) ^ (1 - θ) / (1 - θ) := by
  have hp : 0 < 1 - θ := by linarith
  induction n with
  | zero => simp [zero_rpow hp.ne']
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h := _root_.rpow_one_add_le_one_add_mul_self (s := -1 / ((n : ℝ) + 1))
      (by rw [le_div_iff₀ hn]; nlinarith) hp.le (by linarith : 1 - θ ≤ 1)
    rw [show 1 + -1 / ((n : ℝ) + 1) = (n : ℝ) / (n + 1) by field_simp; ring,
      div_rpow n.cast_nonneg hn.le, div_le_iff₀ (rpow_pos_of_pos hn _)] at h
    have he : ((n : ℝ) + 1) ^ (-θ) = ((n : ℝ) + 1) ^ (1 - θ) / (n + 1) := by
      rw [show -θ = (1 - θ) - 1 by ring, rpow_sub_one hn.ne']
    have hdiff : ((n : ℝ) + 1) ^ (-θ) ≤
        (((n : ℝ) + 1) ^ (1 - θ) - (n : ℝ) ^ (1 - θ)) / (1 - θ) := by
      rw [le_div_iff₀ hp, he]
      have heq : (1 + (1 - θ) * (-1 / ((n : ℝ) + 1))) * ((n : ℝ) + 1) ^ (1 - θ) =
          ((n : ℝ) + 1) ^ (1 - θ) - (1 - θ) * (((n : ℝ) + 1) ^ (1 - θ) / (n + 1)) := by ring
      rw [heq] at h
      nlinarith
    push_cast
    calc
      _ ≤ (n : ℝ) ^ (1 - θ) / (1 - θ) +
          (((n : ℝ) + 1) ^ (1 - θ) - (n : ℝ) ^ (1 - θ)) / (1 - θ) := add_le_add ih hdiff
      _ = _ := by ring

lemma log_quarter_tail_envelope {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    log x * x ^ (-(7 / 4 : ℝ)) ≤
      log a * x ^ (-(7 / 4 : ℝ)) + 4 * a ^ (-(1 / 4 : ℝ)) * x ^ (-(3 / 2 : ℝ)) := by
  have hl := log_le_rpow_div (div_nonneg hx.le ha.le) (by norm_num : (0 : ℝ) < 1 / 4)
  rw [log_div hx.ne' ha.ne'] at hl
  have h : log x ≤ log a + 4 * (x / a) ^ (1 / 4 : ℝ) := by linarith
  apply (mul_le_mul_of_nonneg_right h (rpow_nonneg hx.le _)).trans_eq
  rw [add_mul, div_rpow hx.le ha.le]
  have he : (x ^ (1 / 4 : ℝ) / a ^ (1 / 4 : ℝ)) * x ^ (-(7 / 4 : ℝ)) =
      a ^ (-(1 / 4 : ℝ)) * x ^ (-(3 / 2 : ℝ)) := by
    rw [rpow_neg ha.le, div_eq_mul_inv]
    rw [show x ^ (1 / 4 : ℝ) * (a ^ (1 / 4 : ℝ))⁻¹ * x ^ (-(7 / 4 : ℝ)) =
      (a ^ (1 / 4 : ℝ))⁻¹ * (x ^ (1 / 4 : ℝ) * x ^ (-(7 / 4 : ℝ))) by ring,
      ← rpow_add hx]
    norm_num
  nlinarith [he]

lemma log_quarter_tail_summable (N : ℕ) :
    Summable (fun k : ℕ => log ((k + N + 1 : ℕ) : ℝ) * ((k + N + 1 : ℕ) : ℝ) ^ (-(7 / 4 : ℝ))) := by
  have h1 := (summable_nat_rpow.mpr (by norm_num : -(7 / 4 : ℝ) < -1)).comp_injective
    (show Function.Injective (fun k : ℕ => k + N + 1) by intro a b h; dsimp only at h; omega)
  have h2 := (summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).comp_injective
    (show Function.Injective (fun k : ℕ => k + N + 1) by intro a b h; dsimp only at h; omega)
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg
    (log_nonneg (by exact_mod_cast (show 1 ≤ k + N + 1 by omega))) (rpow_nonneg (by positivity) _))
    _ (h2.mul_left 4)
  intro k
  simpa using log_quarter_tail_envelope (show (0 : ℝ) < (k + N + 1 : ℕ) by positivity)
    (show (0 : ℝ) < 1 by norm_num)

lemma log_quarter_tail_bound (N : ℕ) (hN : 0 < N) :
    (∑' k : ℕ, log ((k + N + 1 : ℕ) : ℝ) * ((k + N + 1 : ℕ) : ℝ) ^ (-(7 / 4 : ℝ))) ≤
      ((4 / 3 : ℝ) * log N + 8) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN)
  have h1 := (summable_nat_rpow.mpr (by norm_num : -(7 / 4 : ℝ) < -1)).comp_injective
    (show Function.Injective (fun k : ℕ => k + N + 1) by intro a b h; dsimp only at h; omega)
  have h2 := (summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).comp_injective
    (show Function.Injective (fun k : ℕ => k + N + 1) by intro a b h; dsimp only at h; omega)
  dsimp only [Function.comp_def] at h1 h2
  have h := (log_quarter_tail_summable N).tsum_le_tsum
    (fun k => log_quarter_tail_envelope (show (0 : ℝ) < (k + N + 1 : ℕ) by positivity) hN0)
    ((h1.mul_left (log N)).add (h2.mul_left (4 * (N : ℝ) ^ (-(1 / 4 : ℝ)))))
  rw [(h1.mul_left (log N)).tsum_add (h2.mul_left (4 * (N : ℝ) ^ (-(1 / 4 : ℝ)))), tsum_mul_left, tsum_mul_left] at h
  have ht1 := shifted_rpow_tail (-(7 / 4 : ℝ)) (by norm_num) N hN
  have ht2 := shifted_rpow_tail (-(3 / 2 : ℝ)) (by norm_num) N hN
  norm_num at ht1 ht2
  have hb := add_le_add (mul_le_mul_of_nonneg_left ht1 hlog)
    (mul_le_mul_of_nonneg_left ht2 (show 0 ≤ 4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) by positivity))
  push_cast at h ⊢
  apply h.trans (hb.trans_eq ?_)
  have he : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) =
      (N : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [← rpow_add hN0]; norm_num
  nlinarith [he]

end CriticalFK.F14

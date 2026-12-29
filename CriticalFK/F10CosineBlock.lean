import CriticalFK.F10FourierDecomposition
import CriticalFK.F10TailEnvelope
import Mathlib.Order.Interval.Finset.Nat

/-! A block of logarithmic-tail atoms forces a quantitative cosine defect. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace CriticalFK.F10

theorem rawWeight_eventual_lower : ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
    (1 / Real.pi ^ 2) * Real.log n ≤ (n : ℝ) ^ 2 * (rawWeight (n : ℤ)).toReal := by
  have hc : (1 / Real.pi ^ 2) < 2 / Real.pi ^ 2 := by exact div_lt_div_of_pos_right (by norm_num) (sq_pos_of_pos Real.pi_pos)
  have he := rawWeight_positive_asymptotic_unshifted.eventually (eventually_gt_nhds hc)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp he
  refine ⟨max N₀ 2, le_max_right _ _, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right N₀ 2).trans hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have h := hN₀ n ((le_max_left _ _).trans hn)
  have hd : (1 / Real.pi ^ 2) < (n : ℝ) ^ 2 * (rawWeight (n : ℤ)).toReal / Real.log n := by
    convert! h using 1 <;> ring
  exact (lt_div_iff₀ hlog).mp hd |>.le

theorem logarithmic_block_atom {c : ℝ} (hc : 0 ≤ c) {N n : ℕ} (hN : 2 ≤ N)
    (hn : N ≤ n) (hn2 : n ≤ 2 * N)
    (hlower : c * Real.log n ≤ (n : ℝ) ^ 2 * (rawWeight (n : ℤ)).toReal) :
    c * Real.log N / (4 * (N : ℝ) ^ 2) ≤ (rawWeight (n : ℤ)).toReal := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnN2 : (n : ℝ) ≤ 2 * N := by exact_mod_cast hn2
  have hlog := Real.log_le_log hNp hnN
  have hsq : (n : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (N : ℝ) ^ 2)).mpr
  have h1 := mul_le_mul_of_nonneg_left hlog hc
  have h2 := mul_le_mul_of_nonneg_right hsq (ENNReal.toReal_nonneg (a := rawWeight (n : ℤ)))
  nlinarith

theorem cosine_block_gap {t : ℝ} {N n : ℕ} (ht : 0 ≤ t)
    (hlo : 1 / 2 ≤ t * N) (hhi : t * N ≤ 1)
    (hn : N ≤ n) (hn2 : n ≤ 2 * N) :
    1 - Real.cos (1 / 2) ≤ 1 - Real.cos (t * n) := by
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnN2 : (n : ℝ) ≤ 2 * N := by exact_mod_cast hn2
  have hlow : 1 / 2 ≤ t * n := hlo.trans (mul_le_mul_of_nonneg_left hnN ht)
  have hupp : t * n ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left hnN2 ht]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (hupp.trans Real.two_le_pi) hlow
  linarith

theorem cosine_half_gap_pos : 0 < 1 - Real.cos (1 / 2) := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0)
    (show (1 / 2 : ℝ) ≤ Real.pi by linarith [Real.two_le_pi]) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.cos_zero] at h
  linarith

theorem raw_charFun_defect_block {c t : ℝ} {N : ℕ} (hc : 0 ≤ c) (hN : 2 ≤ N)
    (ht : 0 ≤ t) (hlo : 1 / 2 ≤ t * N) (hhi : t * N ≤ 1)
    (hlower : ∀ n : ℕ, N ≤ n →
      c * Real.log n ≤ (n : ℝ) ^ 2 * (rawWeight (n : ℤ)).toReal) :
    (c * (1 - Real.cos (1 / 2)) / 4) * (Real.log N / N) ≤
      1 - (MeasureTheory.charFun (latticeLaw rawPMF) t).re := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let I := (Finset.Ico N (2 * N)).map ⟨fun n : ℕ => (n : ℤ), Nat.cast_injective⟩
  have hsum := Summable.sum_le_tsum I
    (fun z _ => mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (Real.cos_le_one _)))
    (raw_cosine_defect_summable t)
  rw [← raw_charFun_defect] at hsum
  simp only [I, Finset.sum_map, Function.Embedding.coeFn_mk] at hsum
  apply le_trans _ hsum
  have hpoint : ∀ n ∈ Finset.Ico N (2 * N),
      (c * Real.log N / (4 * (N : ℝ) ^ 2)) * (1 - Real.cos (1 / 2)) ≤
        (rawWeight (n : ℤ)).toReal * (1 - Real.cos (t * (n : ℤ))) := by
    intro n hn
    have hn1 := (Finset.mem_Ico.mp hn).1
    have hn2 := (Finset.mem_Ico.mp hn).2.le
    exact mul_le_mul (logarithmic_block_atom hc hN hn1 hn2 (hlower n hn1))
      (by simpa using cosine_block_gap ht hlo hhi hn1 hn2) cosine_half_gap_pos.le ENNReal.toReal_nonneg
  have h := Finset.sum_le_sum hpoint
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h
  have hcard : 2 * N - N = N := by omega
  rw [hcard] at h
  convert! h using 1
  field_simp

end CriticalFK.F10

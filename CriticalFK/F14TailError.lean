import CriticalFK.F14VanishingAverage
import CriticalFK.F14RawTailBounds
import CriticalFK.F14TutteBridge
import CriticalFK.F14RegularVariation
import CriticalFK.F14NBLog

namespace CriticalFK.F14
open Real Filter
open scoped Topology

lemma criticalF_square_log_limit :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / log n) * criticalF n)
      atTop (𝓝 (8 / π ^ 2)) := by
  have h := criticalF_asymptotic.mul_const (8 / π ^ 2)
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hl : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  field_simp [Real.pi_ne_zero]

lemma criticalF_scaled_atom_limit (k : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) / log n) * criticalF (n + k)) atTop (𝓝 0) := by
  have hbase := criticalF_square_log_limit.mul
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  simp only [mul_zero] at hbase
  have hr := criticalF_nat_shift criticalF_asymptotic k 0
  simp only [Nat.sub_zero] at hr
  have h := hbase.mul hr
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hf : criticalF n ≠ 0 := (criticalF_pos partition_finite n).ne'
  dsimp only [Function.comp_apply]
  field_simp

lemma criticalF_scaled_tail_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) / log n) * (∑' k, criticalF (n + k)) ≤ B := by
  obtain ⟨A, hA, hb⟩ := criticalF_global_log_bound criticalF_asymptotic
  refine ⟨4 * A, by positivity, ?_⟩
  have hl := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (log 2 + 1))
  filter_upwards [eventually_ge_atTop 2, hl] with n hn hln
  dsimp only [Function.comp_apply] at hln
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog2 : log ((n : ℝ) + 1) ≤ log n + log 2 := by
    rw [← log_mul hn0.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    exact log_le_log (by positivity) (by linarith)
  have ht := criticalF_mixing_tail_bound hA.le hb n (by omega)
  simp_rw [Nat.add_comm _ n] at ht
  calc
    _ ≤ ((n : ℝ) / log n) * (2 * A * ((log ((n : ℝ) + 1) + 1) / ((n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ 4 * A := by
      apply (le_of_sub_nonneg ?_)
      apply (mul_nonneg_iff_of_pos_left (mul_pos hlog (by positivity : 0 < (n : ℝ) + 1))).mp
      field_simp
      nlinarith [mul_nonneg hA.le (show 0 ≤ 2 * log (n : ℝ) - (log ((n : ℝ) + 1) + 1) by linarith),
        mul_nonneg (mul_nonneg hA.le hn0.le)
          (show 0 ≤ 2 * log (n : ℝ) - (log ((n : ℝ) + 1) + 1) by linarith)]

lemma criticalF_tail_error_limit (e : ℕ → ℝ) {M : ℝ}
    (he : ∀ k, 0 ≤ e k) (hM : 0 ≤ M) (hb : ∀ k, e k ≤ M)
    (hl : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((n : ℝ) / log n) * ∑' k, criticalF (n + k) * e k)
      atTop (𝓝 0) := by
  obtain ⟨B, hB, hm⟩ := criticalF_scaled_tail_bound
  have hw (n : ℕ) : 0 ≤ (n : ℝ) / log n := by
    rcases n with _ | n
    · simp
    · exact div_nonneg (by positivity) (log_nonneg (by exact_mod_cast (Nat.succ_pos n)))
  have hs (n : ℕ) : Summable (fun k => criticalF (n + k)) :=
    criticalF_hasSum.summable.comp_injective (add_right_injective n)
  have h := vanishing_weighted_average (fun n k => ((n : ℝ) / log n) * criticalF (n + k)) e
    (fun n k => mul_nonneg (hw n) (criticalF_pos partition_finite _).le) he
    (fun n => (hs n).mul_left _) hB hM
    (by simpa only [tsum_mul_left] using hm) hb criticalF_scaled_atom_limit hl
  apply h.congr
  intro n
  simp only [mul_assoc, tsum_mul_left]

lemma nbLogMean_tail_error_limit :
    Tendsto (fun n : ℕ => ((n : ℝ) / log n) *
      ∑' k, criticalF (n + k) * (nbLogMean k - log (k : ℝ))) atTop (𝓝 0) :=
  criticalF_tail_error_limit _ nbLogMean_error_nonneg (by norm_num)
    nbLogMean_error_bound nbLogMean_error_tendsto

end CriticalFK.F14

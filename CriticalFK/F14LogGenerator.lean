import CriticalFK.F14LogOperator
import CriticalFK.F14TailError
import CriticalFK.F14LogClock

namespace CriticalFK.F14
open Real Filter
open scoped ENNReal Topology

noncomputable def nbLogErrorTail (n : ℕ) : ℝ :=
  ∑' k, criticalF (n + k) * (nbLogMean k - log (k : ℝ))

lemma nbLogErrorTail_summable (n : ℕ) :
    Summable (fun k => criticalF (n + k) * (nbLogMean k - log (k : ℝ))) := by
  have hs := criticalF_hasSum.summable.comp_injective (add_right_injective n)
  exact Summable.of_nonneg_of_le
    (fun k => mul_nonneg (criticalF_pos partition_finite _).le (nbLogMean_error_nonneg k))
    (fun k => mul_le_mul_of_nonneg_left (nbLogMean_error_bound k) (criticalF_pos partition_finite _).le)
    (hs.mul_right 2)

lemma nbLogErrorTail_nonneg (n : ℕ) : 0 ≤ nbLogErrorTail n :=
  tsum_nonneg fun k => mul_nonneg (criticalF_pos partition_finite _).le (nbLogMean_error_nonneg k)

lemma nbLogErrorTail_ennreal (n : ℕ) :
    (∑' k, normalizedPartition (n + k) * ENNReal.ofReal (nbLogMean k - log (k : ℝ))) =
      ENNReal.ofReal (nbLogErrorTail n) := by
  rw [nbLogErrorTail, ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (criticalF_pos partition_finite _).le (nbLogMean_error_nonneg k))
      (nbLogErrorTail_summable n)]
  exact tsum_congr fun k => (ENNReal.ofReal_mul (criticalF_pos partition_finite _).le).symm

lemma raw_shifted_log_ennreal {N : ℕ} (hN : 0 < N) :
    (∑' z : ℤ, F10.rawWeight z * ENNReal.ofReal (log ((N : ℝ) + z))) =
      ENNReal.ofReal (∑' z : ℤ, (F10.rawWeight z).toReal * log ((N : ℝ) + z)) := by
  have hn (z : ℤ) : 0 ≤ log ((N : ℝ) + z) := by
    simpa only [Int.cast_add, Int.cast_natCast] using lattice_log_nonneg ((N : ℤ) + z)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg ENNReal.toReal_nonneg (hn z))
    (raw_shifted_log_summable hN)]
  apply tsum_congr
  intro z
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (F10.rawWeight_ne_top z)]

lemma pointed_log_operator_finite (p : ℕ) (hp : 0 < p) :
    (∑' a, pointedStepCoefficient p a natLogWeight) ≠ ⊤ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [Nat.succ_eq_add_one, pointed_log_operator_identity, nbLogErrorTail_ennreal]
  have hr := raw_shifted_log_ennreal (show 0 < n + 2 by omega)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hr
  rw [hr]
  finiteness

noncomputable def pointedLogGenerator (p : ℕ) : ℝ :=
  (∑' a, pointedStepCoefficient p a natLogWeight).toReal - log ((p : ℝ) + 1)

lemma pointedLogGenerator_eq (n : ℕ) :
    pointedLogGenerator (n + 1) =
      ((∑' z : ℤ, (F10.rawWeight z).toReal * log ((n : ℝ) + 2 + z)) - log ((n : ℝ) + 2)) +
      (1 / 4 : ℝ) * nbLogErrorTail n := by
  unfold pointedLogGenerator
  rw [pointed_log_operator_identity, nbLogErrorTail_ennreal]
  have hr := raw_shifted_log_ennreal (show 0 < n + 2 by omega)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hr
  rw [hr, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (nbLogErrorTail_nonneg n)]
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun z => mul_nonneg ENNReal.toReal_nonneg
    (by simpa only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using
      lattice_log_nonneg ((n : ℤ) + 2 + z)))]
  push_cast
  ring_nf

/-- The pointed one-step logarithmic drift is negligible on the critical
peeling time scale. The regularization by one includes perimeter zero. -/
lemma pointed_log_generator_limit :
    Tendsto (fun p : ℕ => logClock p * pointedLogGenerator p) atTop (𝓝 0) := by
  apply logClock_unshift pointedLogGenerator 1
  have hr := logClock_rescale_shift
    (fun N => (∑' z : ℤ, (F10.rawWeight z).toReal * log ((N : ℝ) + z)) - log (N : ℝ))
    2 raw_shifted_log_generator_limit
  have he := nbLogMean_tail_error_limit.const_mul (1 / 4 : ℝ)
  have h := hr.add he
  simp only [mul_zero, add_zero] at h
  apply h.congr
  intro n
  rw [pointedLogGenerator_eq]
  simp only [Nat.cast_add, Nat.cast_ofNat, logClock, nbLogErrorTail]
  ring

end CriticalFK.F14

import CriticalFK.F14PointedAtoms
import CriticalFK.F14StoppedLog

namespace CriticalFK.F14
open Real Filter
open scoped Topology ENNReal

noncomputable def logRegularizationError (q : ℕ) : ℝ :=
  log ((q : ℝ) + 1) - log (q : ℝ)

lemma logRegularizationError_nonneg (q : ℕ) : 0 ≤ logRegularizationError q := by
  rcases q with _ | q
  · simp [logRegularizationError]
  · unfold logRegularizationError
    apply sub_nonneg.mpr
    exact log_le_log (by positivity) (by push_cast; linarith)

lemma logRegularizationError_le (q : ℕ) :
    logRegularizationError q ≤ 1 / (q : ℝ) := by
  by_cases hq : q = 0
  · simp [hq, logRegularizationError]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  unfold logRegularizationError
  rw [← log_div (by positivity) hq0.ne']
  calc
    _ ≤ ((q : ℝ) + 1) / q - 1 := log_le_sub_one_of_pos (by positivity)
    _ = _ := by field_simp; ring

lemma logRegularizationError_bounded (q : ℕ) : logRegularizationError q ≤ 1 := by
  rcases q with _ | q
  · simp [logRegularizationError]
  · apply (logRegularizationError_le (q + 1)).trans
    exact (div_le_one (by positivity)).2 (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) q])

lemma logRegularizationError_tendsto : Tendsto logRegularizationError atTop (𝓝 0) := by
  exact squeeze_zero logRegularizationError_nonneg logRegularizationError_le
    (by simpa only [Function.comp_def, one_div] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))))

lemma pointed_log_regularization_error_tendsto :
    Tendsto (fun p => ∑' q, (pointedSpineKernel p q).toReal * logRegularizationError q)
      atTop (𝓝 0) :=
  pointedSpineKernel_vanishing_test logRegularizationError logRegularizationError_nonneg
    (by norm_num : (0 : ℝ) ≤ 1) logRegularizationError_bounded logRegularizationError_tendsto

lemma pointed_regularized_log_finite :
    ∀ᶠ p : ℕ in atTop, (∑' q, pointedSpineKernel p q * natLogWeight q) ≠ ⊤ := by
  have hb := logClock_band_small pointedLogGenerator pointed_log_generator_limit (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hb, eventually_ge_atTop 2] with p hp hp2
  have hc := logClock_pos hp2
  exact (stopped_pointed_log_real_bound p (by positivity)
    (fun s hs _ => hp s hs)).1

lemma pointed_regularized_log_hasSum {p : ℕ}
    (hp : (∑' q, pointedSpineKernel p q * natLogWeight q) ≠ ⊤) :
    HasSum (fun q => (pointedSpineKernel p q).toReal * log ((q : ℝ) + 1))
      (∑' q, pointedSpineKernel p q * natLogWeight q).toReal := by
  have h := ENNReal.hasSum_toReal hp
  rw [← ENNReal.tsum_toReal_eq (fun q => ENNReal.ne_top_of_tsum_ne_top hp q)] at h
  have hl (q : ℕ) : 0 ≤ log ((q : ℝ) + 1) :=
    log_nonneg (by have := Nat.cast_nonneg (α := ℝ) q; linarith)
  simpa only [ENNReal.toReal_mul, natLogWeight, ENNReal.toReal_ofReal (hl _)] using h

lemma pointed_log_error_summable (p : ℕ) :
    Summable (fun q => (pointedSpineKernel p q).toReal * logRegularizationError q) := by
  apply Summable.of_nonneg_of_le
    (fun q => mul_nonneg ENNReal.toReal_nonneg (logRegularizationError_nonneg q))
    (fun q => ?_) (pointedSpineKernel_real_hasSum p).summable
  simpa using mul_le_mul_of_nonneg_left (logRegularizationError_bounded q)
    (pointedSpineKernel p q).toReal_nonneg

lemma log_ratio_regularized (p q : ℕ) (hp : 0 < p) :
    log ((q : ℝ) / p) = log ((q : ℝ) + 1) - logRegularizationError q -
      log (p : ℝ) + if q = 0 then log (p : ℝ) else 0 := by
  by_cases hq : q = 0
  · simp [hq, logRegularizationError]
  · rw [if_neg hq, add_zero, logRegularizationError,
      log_div (by exact_mod_cast hq) (by exact_mod_cast hp.ne')]
    ring

lemma pointed_log_drift_identity {p : ℕ} (hp : 0 < p)
    (hf : (∑' q, pointedSpineKernel p q * natLogWeight q) ≠ ⊤) :
    (∑' q, (pointedSpineKernel p q).toReal * log ((q : ℝ) / p)) =
      (∑' q, pointedSpineKernel p q * natLogWeight q).toReal - log ((p : ℝ) + 1) +
        logRegularizationError p -
        (∑' q, (pointedSpineKernel p q).toReal * logRegularizationError q) +
        (pointedSpineKernel p 0).toReal * log (p : ℝ) := by
  have h₁ := pointed_regularized_log_hasSum hf
  have h₂ := (pointed_log_error_summable p).hasSum
  have h₃ := (pointedSpineKernel_real_hasSum p).mul_right (log (p : ℝ))
  have h₄ : HasSum (fun q : ℕ => if q = 0 then
      (pointedSpineKernel p 0).toReal * log (p : ℝ) else 0)
      ((pointedSpineKernel p 0).toReal * log (p : ℝ)) := hasSum_ite_eq 0 _
  have he (q : ℕ) : (pointedSpineKernel p q).toReal * log ((q : ℝ) / p) =
      (pointedSpineKernel p q).toReal * log ((q : ℝ) + 1) -
      (pointedSpineKernel p q).toReal * logRegularizationError q -
      (pointedSpineKernel p q).toReal * log (p : ℝ) +
      if q = 0 then (pointedSpineKernel p 0).toReal * log (p : ℝ) else 0 := by
    rw [log_ratio_regularized p q hp]
    by_cases hq : q = 0 <;> simp [hq] <;> ring
  simp_rw [he]
  rw [((h₁.sub h₂).sub h₃ |>.add h₄).tsum_eq]
  unfold logRegularizationError
  ring

lemma pointed_log_drift :
    Tendsto (fun p => ∑' q, (pointedSpineKernel p q).toReal * log ((q : ℝ) / p))
      atTop (𝓝 0) := by
  have h := ((pointed_regularized_log_drift.add logRegularizationError_tendsto).sub
    pointed_log_regularization_error_tendsto).add pointedSpineKernel_zero_log_tendsto
  simp only [add_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [pointed_regularized_log_finite, eventually_ge_atTop 1] with p hp hp1
  exact (pointed_log_drift_identity (by omega) hp).symm

end CriticalFK.F14

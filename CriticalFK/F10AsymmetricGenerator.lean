import CriticalFK.F10SymmetricKernel
import CriticalFK.F10TailEnvelope

/-! The summable imbalance contributes zero on the logarithmic generator scale. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace CriticalFK.F10

def asymmetricBarrierTerm (lambda : ℝ) (N n : ℕ) : ℝ :=
  ((rawWeight (n : ℤ)).toReal - (rawWeight (-(n : ℤ))).toReal) *
    ((1 + (n : ℝ) / N) ^ (-lambda) - 1)

theorem asymmetricBarrierTerm_bound {lambda : ℝ} (hl : 0 ≤ lambda) (hl1 : lambda ≤ 1)
    {N : ℕ} (hN : 0 < N) (n : ℕ) :
    |asymmetricBarrierTerm lambda N n| ≤ (lambda / N) * |rawDriftPair n| := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [asymmetricBarrierTerm, abs_mul]
  calc
    _ ≤ |(rawWeight (n : ℤ)).toReal - (rawWeight (-(n : ℤ))).toReal| *
        (lambda * ((n : ℝ) / N)) :=
      mul_le_mul_of_nonneg_left (positive_barrier_difference_le hl hl1 (by positivity)) (abs_nonneg _)
    _ = _ := by simp [rawDriftPair, abs_mul]; ring

theorem asymmetricBarrierTerm_summable {lambda : ℝ} (hl : 0 ≤ lambda) (hl1 : lambda ≤ 1)
    (N : ℕ) : Summable (asymmetricBarrierTerm lambda N) := by
  by_cases hN : N = 0
  · subst N
    have heq : asymmetricBarrierTerm lambda 0 = (fun _ : ℕ => (0 : ℝ)) := by
      funext n
      simp [asymmetricBarrierTerm]
    rw [heq]
    exact summable_zero
  apply Summable.of_norm_bounded (rawDriftPair_norm_summable.mul_left (lambda / N))
  intro n
  simpa only [Real.norm_eq_abs] using asymmetricBarrierTerm_bound hl hl1 (Nat.pos_of_ne_zero hN) n

theorem asymmetricBarrierSum_bound {lambda : ℝ} (hl : 0 ≤ lambda) (hl1 : lambda ≤ 1)
    {N : ℕ} (hN : 0 < N) :
    |∑' n, asymmetricBarrierTerm lambda N n| ≤ (lambda / N) * rawDriftBound := by
  have hs := asymmetricBarrierTerm_summable hl hl1 N
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ ∑' n, |asymmetricBarrierTerm lambda N n| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n, (lambda / N) * |rawDriftPair n| :=
      Summable.tsum_le_tsum (asymmetricBarrierTerm_bound hl hl1 hN)
        (by simpa only [Real.norm_eq_abs] using hs.norm)
        (rawDriftPair_norm_summable.mul_left _)
    _ = (lambda / N) * ∑' n, |rawDriftPair n| := tsum_mul_left
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hl hNr.le)
      unfold rawDriftBound
      linarith

theorem asymmetric_barrier_generator_limit {lambda : ℝ}
    (hl : 0 ≤ lambda) (hl1 : lambda ≤ 1) :
    Tendsto (fun N : ℕ => ((N : ℝ) / Real.log N) * ∑' n, asymmetricBarrierTerm lambda N n)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun N : ℕ => (lambda * rawDriftBound) / Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply squeeze_zero_norm' _ hz
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlN : 0 < Real.log (N : ℝ) := Real.log_pos hn
  have hn0 : (N : ℝ) ≠ 0 := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) / Real.log N)]
  calc
    _ ≤ ((N : ℝ) / Real.log N) * ((lambda / N) * rawDriftBound) :=
      mul_le_mul_of_nonneg_left (asymmetricBarrierSum_bound hl hl1 (by omega)) (by positivity)
    _ = _ := by field_simp

end CriticalFK.F10

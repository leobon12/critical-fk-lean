import CriticalFK.F14LogGenerator
import CriticalFK.F14ClockBand
import CriticalFK.F14StoppedError
import CriticalFK.F14PointedSpine

namespace CriticalFK.F14
open Real Filter
open scoped ENNReal Topology

lemma pointed_log_step_bounds {s : ℕ} (hs : 0 < s) {δ : ℝ} (hδ : 0 ≤ δ)
    (hb : |pointedLogGenerator s| ≤ δ) :
    (∑' a, pointedStepCoefficient s a natLogWeight) ≤ natLogWeight s + ENNReal.ofReal δ ∧
    natLogWeight s ≤ (∑' a, pointedStepCoefficient s a natLogWeight) + ENNReal.ofReal δ := by
  have hl : 0 ≤ log ((s : ℝ) + 1) := log_nonneg (by have := Nat.cast_nonneg (α := ℝ) s; linarith)
  obtain ⟨hlo, hup⟩ := abs_le.mp hb
  unfold pointedLogGenerator at hlo hup
  constructor
  · have h := ENNReal.ofReal_le_ofReal (show
      (∑' a, pointedStepCoefficient s a natLogWeight).toReal ≤ log ((s : ℝ) + 1) + δ by linarith)
    simpa only [ENNReal.ofReal_toReal (pointed_log_operator_finite s hs),
      ENNReal.ofReal_add hl hδ, natLogWeight] using h
  · have h := ENNReal.ofReal_le_ofReal (show log ((s : ℝ) + 1) ≤
      (∑' a, pointedStepCoefficient s a natLogWeight).toReal + δ by linarith)
    simpa only [ENNReal.ofReal_add ENNReal.toReal_nonneg hδ,
      ENNReal.ofReal_toReal (pointed_log_operator_finite s hs), natLogWeight] using h

lemma stopped_pointed_log_bounds (p : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hb : ∀ s, InBand p s → 0 < s → |pointedLogGenerator s| ≤ δ) :
    (∑' q, pointedSpineKernel p q * natLogWeight q) ≤
      natLogWeight p + (segmentBudget p : ℝ≥0∞) * ENNReal.ofReal δ ∧
    natLogWeight p ≤ (∑' q, pointedSpineKernel p q * natLogWeight q) +
      (segmentBudget p : ℝ≥0∞) * ENNReal.ofReal δ := by
  have he : normalizedPartition p * vertexPotential p = 1 :=
    ENNReal.mul_inv_cancel (normalizedPartition_ne_zero partition_finite p) (normalizedPartition_ne_top p)
  have hu := segmentChildMoment_error_upper p (fun q => vertexPotential q * natLogWeight q)
    (ENNReal.ofReal δ) (fun s hs hs0 => by
      simp_rw [weighted_oneStep_test s hs0, ENNReal.tsum_mul_left]
      have h := mul_le_mul_of_nonneg_left (pointed_log_step_bounds hs0 hδ (hb s hs hs0)).1
        (show (0 : ℝ≥0∞) ≤ vertexPotential s from zero_le)
      simpa only [mul_add, mul_comm (vertexPotential s) (ENNReal.ofReal δ)] using h)
    (segmentBudget p) p
  have hl := segmentChildMoment_error_lower p (fun q => vertexPotential q * natLogWeight q)
    (ENNReal.ofReal δ) (fun s hs hs0 => by
      simp_rw [weighted_oneStep_test s hs0, ENNReal.tsum_mul_left]
      have h := mul_le_mul_of_nonneg_left (pointed_log_step_bounds hs0 hδ (hb s hs hs0)).2
        (show (0 : ℝ≥0∞) ≤ vertexPotential s from zero_le)
      simpa only [mul_add, mul_comm (vertexPotential s) (ENNReal.ofReal δ)] using h)
    (segmentBudget p) p
  constructor
  · rw [pointedSpineKernel_test]
    apply (mul_le_mul_of_nonneg_left hu (show (0 : ℝ≥0∞) ≤ normalizedPartition p from zero_le)).trans_eq
    calc
      _ = (normalizedPartition p * vertexPotential p) *
          (natLogWeight p + (segmentBudget p : ℝ≥0∞) * ENNReal.ofReal δ) := by ring
      _ = _ := by rw [he, one_mul]
  · have h := mul_le_mul_of_nonneg_left hl (show (0 : ℝ≥0∞) ≤ normalizedPartition p from zero_le)
    have hleft : normalizedPartition p * (vertexPotential p * natLogWeight p) = natLogWeight p := by
      rw [← mul_assoc, he, one_mul]
    rw [hleft, mul_add, ← pointedSpineKernel_test] at h
    have hright : normalizedPartition p * ((segmentBudget p : ℝ≥0∞) *
        ENNReal.ofReal δ * vertexPotential p) = (segmentBudget p : ℝ≥0∞) * ENNReal.ofReal δ := by
      calc
        _ = (normalizedPartition p * vertexPotential p) *
            ((segmentBudget p : ℝ≥0∞) * ENNReal.ofReal δ) := by ring
        _ = _ := by rw [he, one_mul]
    rw [hright] at h
    exact h

lemma stopped_pointed_log_real_bound (p : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hb : ∀ s, InBand p s → 0 < s → |pointedLogGenerator s| ≤ δ) :
    (∑' q, pointedSpineKernel p q * natLogWeight q) ≠ ⊤ ∧
    |(∑' q, pointedSpineKernel p q * natLogWeight q).toReal - log ((p : ℝ) + 1)| ≤
      (segmentBudget p : ℝ) * δ := by
  have h := stopped_pointed_log_bounds p hδ hb
  have hf : (∑' q, pointedSpineKernel p q * natLogWeight q) ≠ ⊤ :=
    ne_top_of_le_ne_top (by unfold natLogWeight; finiteness) h.1
  refine ⟨hf, ?_⟩
  have hu := ENNReal.toReal_mono (by unfold natLogWeight; finiteness) h.1
  have hl := ENNReal.toReal_mono (by finiteness) h.2
  have hlog : 0 ≤ log ((p : ℝ) + 1) := log_nonneg (by have := Nat.cast_nonneg (α := ℝ) p; linarith)
  have hn : natLogWeight p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hd : (segmentBudget p : ℝ≥0∞) * ENNReal.ofReal δ ≠ ⊤ := by finiteness
  have hnreal : (natLogWeight p).toReal = log ((p : ℝ) + 1) := ENNReal.toReal_ofReal hlog
  rw [ENNReal.toReal_add hn hd, hnreal, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal hδ] at hu
  rw [ENNReal.toReal_add hf hd, hnreal, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal hδ] at hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma pointed_regularized_log_drift :
    Tendsto (fun p : ℕ => (∑' q, pointedSpineKernel p q * natLogWeight q).toReal -
      log ((p : ℝ) + 1)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C : ℝ := 1 + π ^ 2 / 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hb := logClock_band_small pointedLogGenerator pointed_log_generator_limit
    (show 0 < ε / (2 * C) by positivity)
  filter_upwards [hb, eventually_ge_atTop 2] with p hp hp2
  have hc := logClock_pos hp2
  have hδ : 0 ≤ (ε / (2 * C)) / logClock p := by positivity
  have h := (stopped_pointed_log_real_bound p hδ (fun s hs _ => hp s hs)).2
  rw [Real.dist_eq, sub_zero]
  apply h.trans_lt
  calc
    (segmentBudget p : ℝ) * ((ε / (2 * C)) / logClock p) ≤
        (C * logClock p) * ((ε / (2 * C)) / logClock p) :=
      mul_le_mul_of_nonneg_right (segmentBudget_clock_bound hp2) hδ
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

end CriticalFK.F14

import CriticalFK.F14PointedSpine
import CriticalFK.F14ClockBand
import CriticalFK.F14KilledOperator

namespace CriticalFK.F14
open Real Filter
open scoped ENNReal Topology

/-- A uniform one-step relative error accumulates for at most the prescribed
number of peeling steps, including the terminal overshoot. -/
lemma stopped_pointed_test_bound (p : ℕ) (g : ℕ → ℝ≥0∞) {δ : ℝ} (hδ : 0 ≤ δ)
    (hb : ∀ s, InBand p s → 0 < s →
      (∑' a, pointedStepCoefficient s a g) ≤ ENNReal.ofReal (1 + δ) * g s) :
    (∑' q, pointedSpineKernel p q * g q) ≤
      ENNReal.ofReal (exp ((segmentBudget p : ℝ) * δ)) * g p := by
  have h := segmentChildMoment_le_exp partition_finite p
    (fun q => vertexPotential q * g q) δ hδ (fun s hs hs0 => by
      simp_rw [weighted_oneStep_test s hs0, ENNReal.tsum_mul_left]
      have hh := mul_le_mul_of_nonneg_left (hb s hs hs0)
        (show (0 : ℝ≥0∞) ≤ vertexPotential s from zero_le)
      simpa only [mul_left_comm (vertexPotential s)] using hh) (segmentBudget p) p
  rw [pointedSpineKernel_test]
  apply (mul_le_mul_of_nonneg_left h
    (show (0 : ℝ≥0∞) ≤ normalizedPartition p from zero_le)).trans_eq
  have he : normalizedPartition p * vertexPotential p = 1 :=
    ENNReal.mul_inv_cancel (normalizedPartition_ne_zero partition_finite p)
      (normalizedPartition_ne_top p)
  calc
    _ = ENNReal.ofReal (exp ((segmentBudget p : ℝ) * δ)) *
        (normalizedPartition p * vertexPotential p) * g p := by ring
    _ = _ := by rw [he, mul_one]

lemma logClock_band_ratio {p s : ℕ} (hp : 4 ≤ p) (hs : InBand p s)
    {B : ℝ} (hB : 0 ≤ B) : B / logClock s ≤ 4 * B / logClock p := by
  have hs2 : 2 ≤ s := by obtain ⟨h, _⟩ := hs; omega
  have hpc := logClock_pos (show 2 ≤ p by omega)
  have hsc := logClock_pos hs2
  rw [div_le_div_iff₀ hsc hpc]
  have h := mul_le_mul_of_nonneg_left (logClock_band hp hs) hB
  nlinarith

lemma pointed_test_bound_of_clock (g : ℕ → ℝ≥0∞) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᶠ s : ℕ in atTop,
      (∑' a, pointedStepCoefficient s a g) ≤
        ENNReal.ofReal (1 + B / logClock s) * g s) :
    ∀ᶠ p : ℕ in atTop, (∑' q, pointedSpineKernel p q * g q) ≤
      ENNReal.ofReal (exp (4 * B * (1 + π ^ 2 / 2))) * g p := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  filter_upwards [eventually_ge_atTop (max 4 (2 * N))] with p hp
  have hp4 : 4 ≤ p := (le_max_left _ _).trans hp
  have hp2 : 2 ≤ p := by omega
  have hδ : 0 ≤ 4 * B / logClock p := by have := logClock_pos hp2; positivity
  have hs : ∀ s, InBand p s → 0 < s →
      (∑' a, pointedStepCoefficient s a g) ≤
        ENNReal.ofReal (1 + 4 * B / logClock p) * g s := by
    intro s hs hs0
    have hn : N ≤ s := by
      have := (le_max_right 4 (2 * N)).trans hp
      have := hs.1
      omega
    exact (hN s hn).trans (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (by linarith [logClock_band_ratio hp4 hs hB])) zero_le)
  apply (stopped_pointed_test_bound p g hδ hs).trans
  apply mul_le_mul_of_nonneg_right _ zero_le
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  calc
    _ ≤ ((1 + π ^ 2 / 2) * logClock p) * (4 * B / logClock p) :=
      mul_le_mul_of_nonneg_right (segmentBudget_clock_bound hp2) hδ
    _ = _ := by field_simp [(logClock_pos hp2).ne']

end CriticalFK.F14

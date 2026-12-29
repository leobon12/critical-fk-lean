import CriticalFK.F10TailEnvelope
import CriticalFK.F10SignedDrift
import CriticalFK.F10RawRealLaw
import CriticalFK.P33Maximal

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P421

/-- The per-side law underlying the shell sum. -/
def sideWeight (z : ℤ) : ℝ := (F10.rawWeight z).toReal / 2

lemma sideWeight_nonneg (z : ℤ) : 0 ≤ sideWeight z := by
  unfold sideWeight
  positivity

lemma sideWeight_ennreal (z : ℤ) :
    ENNReal.ofReal (sideWeight z) = (1 / 2 : ℝ≥0∞) * F10.rawWeight z := by
  rw [sideWeight, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_toReal (F10.rawWeight_ne_top z)]
  norm_num [div_eq_mul_inv, mul_comm]

lemma sideWeight_tail {v : ℕ → ℤ}
    (h : Tendsto (fun n : ℕ => ((n : ℝ)^2 / Real.log n) *
      (F10.rawWeight (v n)).toReal) atTop (𝓝 (2 / Real.pi^2))) :
    Tendsto (fun n : ℕ => sideWeight (v n) /
      (Real.log n / (Real.pi^2 * (n : ℝ)^2))) atTop (𝓝 1) := by
  have H := h.mul_const (Real.pi^2 / 2)
  have he : (2 / Real.pi^2) * (Real.pi^2 / 2) = (1 : ℝ) := by
    field_simp
  rw [he] at H
  convert H using 1
  funext n
  simp only [sideWeight, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- The concrete weights have the logarithmic Cauchy tails, including the
bounded signed truncated mean required by the functional limit theorem. -/
theorem sideWeight_logTail : P33.LogTail sideWeight := by
  refine ⟨sideWeight_nonneg, ?_, sideWeight_tail F10.rawWeight_positive_asymptotic_unshifted,
    sideWeight_tail F10.rawWeight_negative_asymptotic_unshifted, ?_⟩
  · have H := F10.rawWeight_real_summable.hasSum.div_const 2
    rw [F10.rawWeight_real_sum] at H
    exact H
  · refine ⟨F10.rawDriftBound / 2, fun K => ?_⟩
    rw [← P33.sum_signed]
    have he : ∀ k : ℕ, (k : ℝ) * (sideWeight k - sideWeight (-(k : ℤ))) =
        F10.rawDriftPair k / 2 := by
      intro k
      simp only [sideWeight, F10.rawDriftPair]
      ring
    simp only [he, ← Finset.sum_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (F10.rawDriftPair_sum_abs_le _) (by norm_num)

end CriticalFK.P421

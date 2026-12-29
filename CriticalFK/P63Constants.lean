import CriticalFK.S33StatementsEnds
import MoT.S04L4H

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real

namespace CriticalFK.P63

theorem sphere_drift {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    MoT.coneDrift γ (4 - γ ^ 2) = MoT.Q γ - γ := by
  unfold MoT.coneDrift MoT.Q QuantumZipper.Qc
  field_simp
  <;> ring

theorem sphere_drift_pos {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    0 < MoT.coneDrift γ (4 - γ ^ 2) := by
  apply MoT.S04L4.coneDrift_pos hγ
  nlinarith [hγ.1, hγ.2]

theorem density_exponent {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    γ - 2 * MoT.coneDrift γ (4 - γ ^ 2) = 2 * γ - 4 / γ := by
  unfold MoT.coneDrift
  field_simp
  <;> ring

theorem posLog_identity {r : ℝ} (hr : 0 < r) :
    2 * Real.posLog r = |Real.log r| + Real.log r := by
  rw [Real.posLog_eq_log_max_one hr.le]
  rcases le_total r 1 with h | h
  · rw [max_eq_left h, Real.log_one, abs_of_nonpos (Real.log_nonpos hr.le h)]
    ring
  · rw [max_eq_right h, abs_of_nonneg (Real.log_nonneg h)]
    ring

/-- The deterministic mean after the insertion at one. The singular point is
handled later by equality almost everywhere of locally integrable functions. -/
theorem tagMean_identity {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {z : ℂ} (hz : z ≠ 0) :
    -(MoT.coneDrift γ (4 - γ ^ 2)) * |Real.log ‖z‖| -
        MoT.Q γ * Real.log ‖z‖ +
        γ * (-Real.log ‖z - 1‖ + Real.posLog ‖z‖) = S33.tagMean γ z := by
  have hp := posLog_identity (norm_pos_iff.2 hz)
  have he := density_exponent hγ
  rw [sphere_drift hγ] at he ⊢
  unfold S33.tagMean
  linear_combination (MoT.Q γ - γ) * hp + Real.posLog ‖z‖ * he

end CriticalFK.P63

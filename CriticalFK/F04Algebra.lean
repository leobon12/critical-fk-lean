import CriticalFK.F04GeneratorDefinitions

/-! # The algebraic cancellation and drift estimate in Lemma 5.1. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04

theorem harmonic_sum {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y = 1) : harmonicSideValue x + harmonicSideValue y = 0 := by
  have h1 : 1 - x = y := by linarith
  have h2 : 1 - y = x := by linarith
  simp only [harmonicSideValue, h1, h2, Real.log_div hx.ne' hy.ne',
    Real.log_div hy.ne' hx.ne']
  ring

theorem drift_sum {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y = 1) : driftSideValue x + driftSideValue y = -(1 / x + 1 / y) := by
  have h1 : 1 - x = y := by linarith
  have h2 : 1 - y = x := by linarith
  simp only [driftSideValue, h1, h2, Real.log_div hx.ne' hy.ne',
    Real.log_div hy.ne' hx.ne']
  ring

theorem drift_sum_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y = 1) : driftSideValue x + driftSideValue y ≤ -4 := by
  rw [drift_sum hx hy hxy]
  have hp : 0 < x * y := mul_pos hx hy
  have hid : 1 / x + 1 / y = 1 / (x * y) := by
    field_simp
    linarith
  rw [hid]
  have hprod : 4 * (x * y) ≤ 1 := by nlinarith [sq_nonneg (x - y)]
  have hdiv : (4 : ℝ) ≤ 1 / (x * y) := (le_div_iff₀ hp).2 hprod
  linarith

/-- The drift after the `S⁻²` transform, once generator homogeneity is applied. -/
theorem transformed_drift_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    -(x + y) ^ 2 / (2 * x * y) ≤ -2 := by
  apply (div_le_iff₀ (by positivity : 0 < 2 * x * y)).2
  nlinarith [sq_nonneg (x - y)]

end CriticalFK.F04

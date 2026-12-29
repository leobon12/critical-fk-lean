import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace CriticalFK.F14
open MeasureTheory Set
open scoped Interval

/-- The integrand of `G(2)` on page 174. -/
noncomputable def spinePowerIntegrand (v : ℝ) : ℝ :=
  ((1 + v) ^ 2 - 1 + v ^ 2) / ((1 + v) ^ 2 * v ^ 2)

/-- The first parameter derivative of the same integrand at `z = 2`. -/
noncomputable def spineLogIntegrand (v : ℝ) : ℝ :=
  Real.log (1 + v) / v ^ 2 + Real.log v / (1 + v) ^ 2

noncomputable def spinePowerPrimitive (v : ℝ) : ℝ :=
  2 * (Real.log v - Real.log (1 + v))

noncomputable def spineLogPrimitive (v : ℝ) : ℝ :=
  -Real.log (1 + v) / v - Real.log v / (1 + v) +
    2 * (Real.log v - Real.log (1 + v))

theorem spinePowerIntegrand_eq {v : ℝ} (hv : v ≠ 0) (h1 : 1 + v ≠ 0) :
    spinePowerIntegrand v = 2 / (v * (1 + v)) := by
  unfold spinePowerIntegrand
  field_simp
  ring

theorem spinePowerPrimitive_deriv {v : ℝ} (hv : v ≠ 0) (h1 : 1 + v ≠ 0) :
    HasDerivAt spinePowerPrimitive (spinePowerIntegrand v) v := by
  have hlog := (Real.hasDerivAt_log h1).comp v ((hasDerivAt_id v).const_add 1)
  convert! ((Real.hasDerivAt_log hv).sub hlog).const_mul 2 using 1
  rw [spinePowerIntegrand_eq hv h1]
  field_simp
  ring

theorem spineLogPrimitive_deriv {v : ℝ} (hv : v ≠ 0) (h1 : 1 + v ≠ 0) :
    HasDerivAt spineLogPrimitive (spineLogIntegrand v) v := by
  have hlog := (Real.hasDerivAt_log h1).comp v ((hasDerivAt_id v).const_add 1)
  have hA := hlog.neg.div (hasDerivAt_id v) hv
  have hB := (Real.hasDerivAt_log hv).div ((hasDerivAt_id v).const_add 1) h1
  have hC := ((Real.hasDerivAt_log hv).sub hlog).const_mul 2
  convert! (hA.sub hB).add hC using 1
  dsimp [spineLogIntegrand]
  field_simp
  ring

theorem spinePower_integral {a b : ℝ}
    (h : ∀ v ∈ uIcc a b, v ≠ 0 ∧ 1 + v ≠ 0) :
    (∫ v in a..b, spinePowerIntegrand v) = spinePowerPrimitive b - spinePowerPrimitive a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v hv => spinePowerPrimitive_deriv (h v hv).1 (h v hv).2)
  apply ContinuousOn.intervalIntegrable
  intro v hv
  unfold spinePowerIntegrand
  fun_prop (disch := aesop)

theorem spineLog_integral {a b : ℝ}
    (h : ∀ v ∈ uIcc a b, v ≠ 0 ∧ 1 + v ≠ 0) :
    (∫ v in a..b, spineLogIntegrand v) = spineLogPrimitive b - spineLogPrimitive a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v hv => spineLogPrimitive_deriv (h v hv).1 (h v hv).2)
  apply ContinuousOn.intervalIntegrable
  intro v hv
  unfold spineLogIntegrand
  fun_prop (disch := aesop)

theorem spinePowerPrimitive_left : spinePowerPrimitive (-1 / 2) = 0 := by
  norm_num [spinePowerPrimitive, Real.log_div, Real.log_neg_eq_log]

theorem spineLogPrimitive_left : spineLogPrimitive (-1 / 2) = 0 := by
  norm_num [spineLogPrimitive, Real.log_div, Real.log_neg_eq_log]
  ring

end CriticalFK.F14

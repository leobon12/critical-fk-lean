import CriticalFK.P31Intensity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma cutoffDrift_eq (c r δ : ℝ) (skew : Bool) :
    cutoffDrift c r skew δ =
      c * (1 - positiveWeight skew r) * δ ^ (1 - r) / (r - 1) := by
  by_cases hr : r = 1 <;> simp [cutoffDrift, hr]

@[simp] lemma cutoffDrift_symmetric (c r δ : ℝ) : cutoffDrift c r false δ = 0 := by
  simp [cutoffDrift_eq]

@[simp] lemma cutoffDrift_critical (c δ : ℝ) (skew : Bool) :
    cutoffDrift c 1 skew δ = 0 := by
  simp [cutoffDrift]

lemma imbalance_quotient_limit :
    Tendsto (fun r : ℝ => (1 + Real.cos (Real.pi * r)) / (r - 1))
      (𝓝 1) (𝓝 0) := by
  have hd : HasDerivAt (fun r : ℝ => Real.cos (Real.pi * r)) 0 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul Real.pi).cos
  have heq : Function.update
      (fun r : ℝ => (Real.cos (Real.pi * r) - Real.cos (Real.pi * 1)) / (r - 1))
      1 0 = (fun r : ℝ => (1 + Real.cos (Real.pi * r)) / (r - 1)) := by
    funext r
    by_cases hr : r = 1
    · simp [hr]
    · simp [Function.update_of_ne hr, add_comm]
  have h := hd.continuousAt_div.tendsto
  rw [heq] at h
  simpa using h

theorem cutoff_drift_limit (c δ : ℝ) (hδ : 0 < δ) (skew : Bool) :
    Tendsto (fun r : ℝ => cutoffDrift c r skew δ) (𝓝 1) (𝓝 0) := by
  cases skew with
  | false => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝 1) (𝓝 0))
  | true =>
    have hp : Tendsto (fun r : ℝ => δ ^ (1 - r)) (𝓝 1) (𝓝 1) := by
      have hsub : Tendsto (fun r : ℝ => 1 - r) (𝓝 1) (𝓝 (1 - (1 : ℝ))) :=
        tendsto_const_nhds.sub tendsto_id
      simpa only [Function.comp_def, sub_self, Real.rpow_zero] using
        ((Real.continuous_const_rpow hδ.ne').tendsto (1 - (1 : ℝ))).comp hsub
    have h := ((tendsto_const_nhds (x := c)).mul imbalance_quotient_limit).mul hp
    convert h using 1
    · funext r
      simp only [cutoffDrift_eq, positiveWeight, ↓reduceIte, sub_neg_eq_add]
      ring
    · simp

end CriticalFK.P31

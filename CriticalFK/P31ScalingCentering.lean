import CriticalFK.P31Centering

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma cutoffDrift_scale (c r : ℝ) (skew : Bool) {a δ t : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (he : a ^ r * t = 1) :
    cutoffDrift c r skew δ = a * t * cutoffDrift c r skew (δ / a) := by
  rw [cutoffDrift_eq, cutoffDrift_eq, Real.div_rpow hδ.le ha.le,
    Real.rpow_sub ha, Real.rpow_one]
  have har := Real.rpow_pos_of_pos ha r
  field_simp
  rw [show c * (1 - positiveWeight skew r) * t * a ^ r =
    c * (1 - positiveWeight skew r) * (a ^ r * t) by ring, he, mul_one]

lemma stable_scale_power {r : ℝ} (hr : 0 < r) {t : ℝ≥0} (ht : 0 < t) :
    ((t : ℝ) ^ (-1 / r)) ^ r = (t : ℝ)⁻¹ := by
  rw [← Real.rpow_mul t.coe_nonneg, div_mul_cancel₀ _ hr.ne', Real.rpow_neg_one]

end CriticalFK.P31

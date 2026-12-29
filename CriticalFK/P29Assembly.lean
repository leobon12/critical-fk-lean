import CriticalFK.P29RadialLusinN
import CriticalFK.P29WeakDerivative

noncomputable section
open Set MeasureTheory Filter Topology Metric IGBlueprint
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- Assembly of the analytic conclusions; the remaining metric step is
bounded equal-radius distortion at every source point. -/
theorem metricConclusion_of_linearDistortion (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ z ∈ f.source, S16.quarterEccentricity f z ≤ (K : ℝ≥0∞))
    (hlinear : ∃ C : ℝ≥0, ∀ x ∈ f.source, linearDistortion f x ≤ (C : ℝ≥0∞)) :
    MetricConclusion f K :=
  ⟨w12_of_quarter_bound f K h, lusinN_of_quarter_bound f K h,
    inverse_lusinN_of_quarter_bound f K h, differential_of_quarter_bound f K h, hlinear⟩

end CriticalFK.P29

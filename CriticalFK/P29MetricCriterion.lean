import CriticalFK.P29EqualRadii
import CriticalFK.P29Assembly

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- Equal-radius distortion is uniformly bounded at every source point,
including the exceptional points of the almost-everywhere differential. -/
theorem linearDistortion_of_quarter_bound (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ z ∈ f.source, S16.quarterEccentricity f z ≤ (K : ℝ≥0∞))
    {x : ℂ} (hx : x ∈ f.source) :
    linearDistortion f x ≤ (metricDistortionConstant K : ℝ≥0∞) := by
  obtain ⟨b, hb, hbs⟩ := Metric.isOpen_iff.mp f.open_source x hx
  have hbuffer : closedBall x (b / 2) ⊆ f.source :=
    (closedBall_subset_ball (half_lt_self hb)).trans hbs
  obtain ⟨n, hn⟩ := exists_uniform_scale f (Q := f.source) hx (half_pos hb) hbuffer
    (h x hx) (show K < K + 1 by simp)
  let δ := min (b / 2) ((n + 1 : ℝ)⁻¹)
  have hδ : 0 < δ := lt_min (half_pos hb) (by positivity)
  apply Filter.limsup_le_of_le (by isBoundedDefault)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hδ (by norm_num : 0 < (4 : ℝ))))]
    with r hr hrd
  change 0 < r at hr
  change r < δ / 4 at hrd
  have hrδ : 4 * r ≤ δ := by linarith
  have hs : closedBall x (4 * r) ⊆ f.source :=
    (closedBall_subset_closedBall (hrδ.trans (min_le_left _ _))).trans hbuffer
  have hq := metric_of_mem_uniformMetricSet f hn (by positivity : 0 < 4 * r) hrδ hs
  have heq : (4 * r) / 4 = r := by ring
  rw [heq] at hq
  exact ENNReal.div_le_of_le_mul (equal_radius_bound f K h hr hs hq)

/-- The planar two-radius criterion with its Sobolev, measure-class,
classical differential and everywhere metric conclusions. -/
theorem metric_criterion (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ x ∈ f.source, S16.quarterEccentricity f x ≤ (K : ℝ≥0∞)) :
    MetricConclusion f K :=
  metricConclusion_of_linearDistortion f K h
    ⟨metricDistortionConstant K, fun _ hx => linearDistortion_of_quarter_bound f K h hx⟩

end CriticalFK.P29

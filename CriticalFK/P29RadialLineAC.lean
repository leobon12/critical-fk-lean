import CriticalFK.P29RadialLineLength
import CriticalFK.P29ArcMeasure
import CriticalFK.P29StripDensity

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace CriticalFK.P29

/-- Absolute continuity of a horizontal restriction at a line where the
localized image area has finite strip density. -/
theorem radial_absolutelyContinuous_horizontal_of_strip
    (f : OpenPartialHomeomorph ℂ ℂ) {Q : Set ℂ}
    (hQ : IsCompact Q) (hsource : Q ⊆ f.source)
    (y a b : ℝ) {A : ℝ} (hA : 1 ≤ A) (H M : ℝ≥0)
    {d : ℝ} (hd : 0 < d)
    (hbuffer : ∀ z ∈ Q, closedBall z d ⊆ f.source)
    (hballs : ∀ t ∈ uIcc a b, closedBall (Complex.mk t y) d ⊆ Q)
    (hcontrol : RadialControl f f.source A H)
    (hstrip : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      imageMeasure f Q {z | dist z.im y ≤ r} ≤ (M : ℝ≥0∞) * ENNReal.ofReal r) :
    AbsolutelyContinuousOnInterval (fun t : ℝ => f (Complex.mk t y)) a b := by
  have hSI : ∀ t ∈ uIcc a b, Complex.mk t y ∈ f.source :=
    fun t ht => hsource (hballs t ht (mem_closedBall_self hd.le))
  have hfinite : Measure.hausdorffMeasure 1
      ((fun t : ℝ => f (Complex.mk t y)) '' uIcc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (radial_hausdorff_line_image_le_length f hQ hsource isCompact_uIcc y hA H M hd
        hbuffer hballs hcontrol hstrip)
  haveI := isFiniteMeasure_lineLengthMeasure f y a b hfinite
  apply absolutelyContinuous_of_increment_measure _ a b (lineLengthMeasure f y a b)
  · apply measure_ac_of_compact_null
    intro E hE hnull
    rw [lineLengthMeasure_apply f y a b hSI hE.measurableSet]
    exact radial_hausdorff_line_image_null f hQ hsource (hE.inter isCompact_uIcc) y hA H M hd
      hbuffer (fun t ht => hballs t ht.2) hcontrol hstrip
      (measure_mono_null inter_subset_left hnull)
  · intro c hc d hd
    exact lineLengthMeasure_increment f y a b hSI hfinite hc hd

/-- The metric hypothesis implies ACL on every buffered compact patch.
The exceptional set depends on the patch, and works for all subintervals. -/
theorem radial_ae_absolutelyContinuous_horizontal
    (f : OpenPartialHomeomorph ℂ ℂ) {Q : Set ℂ}
    (hQ : IsCompact Q) (hsource : Q ⊆ f.source)
    {A : ℝ} (hA : 1 ≤ A) (H : ℝ≥0) (hcontrol : RadialControl f f.source A H)
    {d : ℝ} (hd : 0 < d)
    (hbuffer : ∀ z ∈ Q, closedBall z d ⊆ f.source) :
    ∀ᵐ y ∂(volume : Measure ℝ), ∀ a b : ℝ,
      (∀ t ∈ uIcc a b, closedBall (Complex.mk t y) d ⊆ Q) →
      AbsolutelyContinuousOnInterval (fun t : ℝ => f (Complex.mk t y)) a b := by
  haveI := isFiniteMeasure_imageMeasure f hQ hsource
  filter_upwards [ae_eventually_strip_measure_bound (imageMeasure f Q)] with y hy
  obtain ⟨M, hM⟩ := hy
  intro a b hballs
  exact radial_absolutelyContinuous_horizontal_of_strip f hQ hsource y a b
    hA H M hd hbuffer hballs hcontrol hM

end CriticalFK.P29

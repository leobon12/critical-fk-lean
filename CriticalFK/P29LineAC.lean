import CriticalFK.P29LineLength
import CriticalFK.P29ArcMeasure
import CriticalFK.P29StripDensity

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace CriticalFK.P29

/-- Absolute continuity of a horizontal restriction at a line where the
localized image area has finite strip density. -/
theorem absolutelyContinuous_horizontal_of_strip
    (f : OpenPartialHomeomorph ℂ ℂ) {Q : Set ℂ}
    (hQ : IsCompact Q) (hsource : Q ⊆ f.source)
    (y a b : ℝ) {K H M : ℝ≥0} (hKH : K < H)
    {d : ℝ} (hd : 0 < d)
    (hbuffer : ∀ z ∈ Q, closedBall z d ⊆ f.source)
    (hballs : ∀ t ∈ uIcc a b, closedBall (Complex.mk t y) d ⊆ Q)
    (hmetric : ∀ t ∈ uIcc a b,
      S16.quarterEccentricity f (Complex.mk t y) ≤ (K : ℝ≥0∞))
    (hstrip : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      imageMeasure f Q {z | dist z.im y ≤ r} ≤ (M : ℝ≥0∞) * ENNReal.ofReal r) :
    AbsolutelyContinuousOnInterval (fun t : ℝ => f (Complex.mk t y)) a b := by
  have hSI : ∀ t ∈ uIcc a b, Complex.mk t y ∈ f.source :=
    fun t ht => hsource (hballs t ht (mem_closedBall_self hd.le))
  have hfinite : Measure.hausdorffMeasure 1
      ((fun t : ℝ => f (Complex.mk t y)) '' uIcc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hausdorff_line_image_le_length f hQ hsource isCompact_uIcc y hKH hd
        hbuffer hballs hmetric hstrip)
  haveI := isFiniteMeasure_lineLengthMeasure f y a b hfinite
  apply absolutelyContinuous_of_increment_measure _ a b (lineLengthMeasure f y a b)
  · apply measure_ac_of_compact_null
    intro E hE hnull
    rw [lineLengthMeasure_apply f y a b hSI hE.measurableSet]
    exact hausdorff_line_image_null f hQ hsource (hE.inter isCompact_uIcc) y hKH hd
      hbuffer (fun t ht => hballs t ht.2) (fun t ht => hmetric t ht.2) hstrip
      (measure_mono_null inter_subset_left hnull)
  · intro c hc d hd
    exact lineLengthMeasure_increment f y a b hSI hfinite hc hd

/-- The metric hypothesis implies ACL on every buffered compact patch.
The exceptional set depends on the patch, and works for all subintervals. -/
theorem ae_absolutelyContinuous_horizontal
    (f : OpenPartialHomeomorph ℂ ℂ) {Q : Set ℂ}
    (hQ : IsCompact Q) (hsource : Q ⊆ f.source)
    {K : ℝ≥0} (hmetric : ∀ z ∈ f.source, S16.quarterEccentricity f z ≤ (K : ℝ≥0∞))
    {d : ℝ} (hd : 0 < d)
    (hbuffer : ∀ z ∈ Q, closedBall z d ⊆ f.source) :
    ∀ᵐ y ∂(volume : Measure ℝ), ∀ a b : ℝ,
      (∀ t ∈ uIcc a b, closedBall (Complex.mk t y) d ⊆ Q) →
      AbsolutelyContinuousOnInterval (fun t : ℝ => f (Complex.mk t y)) a b := by
  haveI := isFiniteMeasure_imageMeasure f hQ hsource
  filter_upwards [ae_eventually_strip_measure_bound (imageMeasure f Q)] with y hy
  obtain ⟨M, hM⟩ := hy
  intro a b hballs
  exact absolutelyContinuous_horizontal_of_strip f hQ hsource y a b
    (show K < K + 1 by simp) hd hbuffer hballs
    (fun t ht => hmetric _ (hsource (hballs t ht (mem_closedBall_self hd.le)))) hM

end CriticalFK.P29

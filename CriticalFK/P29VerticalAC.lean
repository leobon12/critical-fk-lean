import CriticalFK.P29Isometry

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace CriticalFK.P29

/-- The same ACL statement in the other coordinate direction. -/
theorem ae_absolutelyContinuous_vertical
    (f : OpenPartialHomeomorph ℂ ℂ) {Q : Set ℂ}
    (hQ : IsCompact Q) (hsource : Q ⊆ f.source)
    {K : ℝ≥0} (hmetric : ∀ z ∈ f.source, S16.quarterEccentricity f z ≤ (K : ℝ≥0∞))
    {d : ℝ} (hd : 0 < d)
    (hbuffer : ∀ z ∈ Q, closedBall z d ⊆ f.source) :
    ∀ᵐ x ∂(volume : Measure ℝ), ∀ a b : ℝ,
      (∀ t ∈ uIcc a b, closedBall (Complex.mk x t) d ⊆ Q) →
      AbsolutelyContinuousOnInterval (fun t : ℝ => f (Complex.mk x t)) a b := by
  let e := coordinateSwap
  let g := precomposeIsometry f e
  let Q' := e ⁻¹' Q
  have hQ' : IsCompact Q' := e.toHomeomorph.isCompact_preimage.mpr hQ
  have hsource' : Q' ⊆ g.source := by
    intro z hz
    simpa only [g, precomposeIsometry_source, mem_preimage] using hsource hz
  have hbuffer' : ∀ z ∈ Q', closedBall z d ⊆ g.source := by
    intro z hz w hw
    have hdist : dist (e w) (e z) ≤ d := by
      simpa only [e.dist_eq] using (mem_closedBall.mp hw)
    simpa only [g, precomposeIsometry_source, mem_preimage] using hbuffer (e z) hz hdist
  filter_upwards [ae_absolutelyContinuous_horizontal g hQ' hsource'
    (metric_precomposeIsometry f e hmetric) hd hbuffer'] with x hx
  intro a b hballs
  have hh := hx a b (fun t ht w hw => by
    change e w ∈ Q
    apply hballs t ht
    have hdist : dist (e w) (e (Complex.mk t x)) ≤ d := by
      simpa only [e.dist_eq] using (mem_closedBall.mp hw)
    exact hdist)
  exact hh

end CriticalFK.P29

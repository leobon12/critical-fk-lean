import CriticalFK.P29Isometry
import CriticalFK.P29RadialLineAC
import CriticalFK.P29CoordinateLines

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace CriticalFK.P29

/-- Translating displacement vectors transports radial control by any isometry. -/
theorem radialControl_precomposeIsometry (f : OpenPartialHomeomorph ℂ ℂ)
    (e : ℂ ≃ᵢ ℂ) {A H : ℝ} (h : RadialControl f f.source A H) :
    RadialControl (precomposeIsometry f e) (precomposeIsometry f e).source A H := by
  intro x hx
  obtain ⟨δ, hδ, hb⟩ := h (e x) (by simpa using hx)
  refine ⟨δ, hδ, fun u v hv hvδ huv => ?_⟩
  have he (w : ℂ) : ‖e (x + w) - e x‖ = ‖w‖ := by
    rw [← dist_eq_norm, e.dist_eq]
    simp [dist_eq_norm]
  have hh := hb (e (x + u) - e x) (e (x + v) - e x)
    (by simpa only [he] using hv) (by simpa only [he] using hvδ)
    (by simpa only [he] using huv)
  simpa only [add_sub_cancel, precomposeIsometry_apply] using hh

/-- The same ACL statement in the other coordinate direction. -/
theorem radial_ae_absolutelyContinuous_vertical
    (f : OpenPartialHomeomorph ℂ ℂ) {Q : Set ℂ}
    (hQ : IsCompact Q) (hsource : Q ⊆ f.source)
    {A : ℝ} (hA : 1 ≤ A) (H : ℝ≥0) (hcontrol : RadialControl f f.source A H)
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
  filter_upwards [radial_ae_absolutelyContinuous_horizontal g hQ' hsource' hA H
    (radialControl_precomposeIsometry f e hcontrol) hd hbuffer'] with x hx
  intro a b hballs
  have hh := hx a b (fun t ht w hw => by
    change e w ∈ Q
    apply hballs t ht
    have hdist : dist (e w) (e (Complex.mk t x)) ≤ d := by
      simpa only [e.dist_eq] using (mem_closedBall.mp hw)
    exact hdist)
  exact hh

theorem radial_ae_absolutelyContinuous_coordinate
    (f : OpenPartialHomeomorph ℂ ℂ) {Q : Set ℂ}
    (hQ : IsCompact Q) (hsource : Q ⊆ f.source)
    {A : ℝ} (hA : 1 ≤ A) (H : ℝ≥0) (hcontrol : RadialControl f f.source A H)
    {d : ℝ} (hd : 0 < d) (hbuffer : ∀ z ∈ Q, closedBall z d ⊆ f.source)
    (i : Fin 2) :
    ∀ᵐ y ∂(volume : Measure ℝ), ∀ a b : ℝ,
      (∀ t ∈ uIcc a b, closedBall (coordinateLine i y t) d ⊆ Q) →
      AbsolutelyContinuousOnInterval (fun t : ℝ => f (coordinateLine i y t)) a b := by
  fin_cases i
  · exact radial_ae_absolutelyContinuous_horizontal f hQ hsource hA H hcontrol hd hbuffer
  · exact radial_ae_absolutelyContinuous_vertical f hQ hsource hA H hcontrol hd hbuffer

end CriticalFK.P29

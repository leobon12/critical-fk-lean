import CriticalFK.P91Circle

/-! P613: length labels under an ordered circle homeomorphism. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P613
open S04

theorem circle_aemeasurable {ν : Measure ℂ} {f : ℂ → ℂ}
    (hν : ν boundaryCircleᶜ = 0) (hc : ContinuousOn f boundaryCircle) :
    AEMeasurable f ν := by
  have hr : ν.restrict boundaryCircle = ν := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; exact hν)
  rw [← hr]
  exact hc.aemeasurable P91.measurableSet_circle

/-- Rooted, orientation-preserving boundary maps carry fractional length labels. -/
theorem label_covariant {ν ν' : Measure ℂ} {s : ℝ} {f : ℂ → ℂ}
    (hs : 0 < s) (H : CircleLength ν s) (H' : CircleLength ν' s)
    (hc : ContinuousOn f boundaryCircle) (hm : MapsTo f boundaryCircle boundaryCircle)
    (hf : ν.map f = ν')
    (ho : ∀ z ∈ boundaryCircle, ∀ w ∈ boundaryCircle,
      turn 1 (f z) < turn 1 (f w) ↔ turn 1 z < turn 1 w)
    (t : ℝ) : f (boundaryLabel ν 1 t) = boundaryLabel ν' 1 t := by
  have h1 : (1 : ℂ) ∈ boundaryCircle := by show ‖(1 : ℂ)‖ = 1; simp
  have ht : Int.fract t ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  let y := boundaryLabel ν 1 (Int.fract t)
  have hy : y ∈ boundaryCircle := P91.label_mem ν h1 _
  have hmass : ν' (initialArc 1 (turn 1 (f y))) = ν (initialArc 1 (turn 1 y)) := by
    rw [← hf, Measure.map_apply_of_aemeasurable (circle_aemeasurable H.1 hc)
      (P91.measurableSet_arc _ _)]
    have ha : ∀ᵐ z ∂ν, z ∈ boundaryCircle := by rw [ae_iff]; exact H.1
    apply measure_congr
    apply Filter.eventuallyEqSet_iff.2
    filter_upwards [ha] with z hz
    exact and_congr (iff_of_true (hm hz) hz) (ho z hz y hy)
  have hcdf : P91.cdf ν' s 1 (turn 1 (f y)) = Int.fract t := by
    rw [P91.cdf, hmass]
    exact P91.turn_label hs H h1 ht
  have hlabel := P91.label_cdf_turn hs H' h1 (hm hy)
  rw [hcdf, P91.label_fract] at hlabel
  simpa only [y, P91.label_fract] using hlabel.symm

#print axioms label_covariant
end CriticalFK.P613

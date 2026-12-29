import CriticalFK.P29RadialImageArea
import CriticalFK.P29EnergyMeasure
import CriticalFK.P29RadialDifferential
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace CriticalFK.P29

theorem radial_isFiniteMeasure_energyMeasure (f : OpenPartialHomeomorph ℂ ℂ) {A : ℝ}
    (hA : 1 ≤ A) (H : ℝ≥0) (h : RadialControl f f.source A H)
    {Q : Set ℂ} (hQ : IsCompact Q) (hs : Q ⊆ f.source) :
    IsFiniteMeasure (energyMeasure f Q) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_sq_norm_fderiv_of_radialControl f (lt_of_lt_of_le zero_lt_one hA) H.coe_nonneg h hQ hs)
    (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

/-- Each image disk is bounded by the energy on a disk four times as large. -/
theorem radial_image_area_le_energyMeasure (f : OpenPartialHomeomorph ℂ ℂ) {A : ℝ}
    (hA : 1 ≤ A) (H : ℝ≥0) (h : RadialControl f f.source A H)
    {Q : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hs : closedBall c (6 * r) ⊆ f.source) (hQ : closedBall c (4 * r) ⊆ Q) :
    volume (f '' closedBall c r) ≤ ENNReal.ofReal (64 * Real.pi) *
      energyMeasure f Q (closedBall c (4 * r)) := by
  let B := closedBall c (4 * r)
  let F : ℂ → ℝ := B.indicator (fun z => ‖fderiv ℝ f z‖ ^ 2)
  have hB : MeasurableSet B := measurableSet_closedBall
  have hsource : B ⊆ f.source :=
    (closedBall_subset_closedBall (by linarith : 4 * r ≤ 6 * r)).trans hs
  have hi := integrableOn_sq_norm_fderiv_of_radialControl f (lt_of_lt_of_le zero_lt_one hA) H.coe_nonneg h (isCompact_closedBall c (4 * r)) hsource
  have hFi : Integrable F := hi.integrable_indicator hB
  have hF0 : ∀ z, 0 ≤ F z := fun z => indicator_nonneg (fun _ _ => sq_nonneg _) z
  have hFd : ∀ z ∈ closedBall c (4 * r), ‖fderiv ℝ f z‖ ^ 2 ≤ F z := by
    intro z hz
    simp only [F, B, indicator_of_mem hz, le_refl]
  have hh := radial_image_area_le_patch_energy f hA H h hr hs hFi hF0 hFd
  apply hh.trans_eq
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 64 * Real.pi)]
  congr 1
  rw [show (∫ z, F z) = ∫ z in B, ‖fderiv ℝ f z‖ ^ 2 from integral_indicator hB,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  exact (energyMeasure_apply f hB hQ).symm

end CriticalFK.P29

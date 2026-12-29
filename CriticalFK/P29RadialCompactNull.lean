import CriticalFK.P29RadialEnergyMeasure
import CriticalFK.P29PlanePacking
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace CriticalFK.P29

/-- Finite separated covers turn the disk estimate into an estimate on
an arbitrary compact set, with the energy taken over any open neighborhood. -/
theorem radial_compact_image_area_le_open_energy (f : OpenPartialHomeomorph ℂ ℂ) {A : ℝ}
    (hA : 1 ≤ A) (H : ℝ≥0) (h : RadialControl f f.source A H)
    {E Q U : Set ℂ} (hE : IsCompact E) {δ : ℝ} (hδ : 0 < δ)
    (hbuf : ∀ x ∈ E, closedBall x δ ⊆ Q) (hQ : Q ⊆ f.source)
    (hU : IsOpen U) (hEU : E ⊆ U) :
    volume (f '' E) ≤ (ENNReal.ofReal (64 * Real.pi) * 100) * energyMeasure f Q U := by
  obtain ⟨η, hη, hηU⟩ := hE.exists_cthickening_subset_open hU hEU
  let r := min δ η / 8
  have hr : 0 < r := by dsimp [r]; positivity
  have hrd : 6 * r ≤ δ := by
    have := min_le_left δ η
    dsimp [r]
    linarith [lt_min hδ hη]
  have hrη : 4 * r ≤ η := by
    have := min_le_right δ η
    dsimp [r]
    linarith [lt_min hδ hη]
  obtain ⟨s, hsE, hsep, hcover⟩ := exists_separated_plane_cover hE hr
  have hballsQ : ∀ x ∈ s, closedBall x (4 * r) ⊆ Q := by
    intro x hx
    exact (closedBall_subset_closedBall (by linarith)).trans (hbuf x (hsE hx))
  have hballsU : ∀ x ∈ s, closedBall x (4 * r) ⊆ U := by
    intro x hx
    exact ((closedBall_subset_closedBall hrη).trans
      (closedBall_subset_cthickening (hsE hx) η)).trans hηU
  have himages : f '' E ⊆ ⋃ x ∈ s, f '' closedBall x r := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hzx⟩ := hcover z hz
    exact mem_iUnion₂.mpr ⟨x, hx, z, mem_closedBall.mpr hzx, rfl⟩
  calc
    volume (f '' E) ≤ volume (⋃ x ∈ s, f '' closedBall x r) := measure_mono himages
    _ ≤ ∑ x ∈ s, volume (f '' closedBall x r) := measure_biUnion_finset_le _ _
    _ ≤ ∑ x ∈ s, ENNReal.ofReal (64 * Real.pi) *
        energyMeasure f Q (closedBall x (4 * r)) := by
      apply Finset.sum_le_sum
      intro x hx
      exact radial_image_area_le_energyMeasure f hA H h hr
        (((closedBall_subset_closedBall hrd).trans (hbuf x (hsE hx))).trans hQ)
        (hballsQ x hx)
    _ = ENNReal.ofReal (64 * Real.pi) *
        ∑ x ∈ s, energyMeasure f Q (closedBall x (4 * r)) := by rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (64 * Real.pi) * (100 * energyMeasure f Q U) :=
      mul_le_mul' le_rfl (sum_plane_disk_measure_le _ hr hsep hU.measurableSet hballsU)
    _ = _ := (mul_assoc _ _ _).symm

/-- Compact source null sets have null images. -/
theorem compact_image_null_of_radialControl (f : OpenPartialHomeomorph ℂ ℂ) {A : ℝ}
    (hA : 1 ≤ A) (H : ℝ≥0) (h : RadialControl f f.source A H)
    {E : Set ℂ} (hE : IsCompact E) (hEs : E ⊆ f.source) (hnull : volume E = 0) :
    volume (f '' E) = 0 := by
  obtain ⟨δ₁, hδ₁, hs⟩ := hE.exists_cthickening_subset_open f.open_source hEs
  obtain ⟨δ₂, hδ₂, hc⟩ := hE.exists_isCompact_cthickening
  let δ := min δ₁ δ₂
  let Q := cthickening δ E
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hQ : IsCompact Q := hc.of_isClosed_subset isClosed_cthickening
    (cthickening_mono (min_le_right _ _) E)
  have hQs : Q ⊆ f.source := (cthickening_mono (min_le_left _ _) E).trans hs
  have hbuf : ∀ x ∈ E, closedBall x δ ⊆ Q := fun _ hx => closedBall_subset_cthickening hx δ
  let ν := energyMeasure f Q
  haveI : IsFiniteMeasure ν := radial_isFiniteMeasure_energyMeasure f hA H h hQ hQs
  have hn : ν E = 0 := energyMeasure_ac f Q hnull
  let C : ℝ≥0∞ := ENNReal.ofReal (64 * Real.pi) * 100
  have hC0 : C ≠ 0 := by dsimp [C]; positivity
  have hCtop : C ≠ ∞ := by dsimp [C]; finiteness
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨U, hEU, hU, hνU⟩ := E.exists_isOpen_lt_of_lt (μ := ν) ((ε : ℝ≥0∞) / C)
    (by rw [hn]; exact ENNReal.div_pos (by exact_mod_cast hε.ne') hCtop)
  have hb := radial_compact_image_area_le_open_energy f hA H h hE hδ hbuf hQs hU hEU
  change volume (f '' E) ≤ C * ν U at hb
  simpa only [bot_eq_zero, zero_add] using hb.trans
    ((mul_le_mul' le_rfl hνU.le).trans_eq (ENNReal.mul_div_cancel hC0 hCtop))

end CriticalFK.P29

import CriticalFK.P29ImageBalls
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace CriticalFK.P29

/-- A measurable total inverse; values off the target are irrelevant to the
localized image measure. -/
def measurableInverse (f : OpenPartialHomeomorph ℂ ℂ) : ℂ → ℂ :=
  f.target.piecewise f.symm (fun _ => 0)

theorem measurable_measurableInverse (f : OpenPartialHomeomorph ℂ ℂ) :
    Measurable (measurableInverse f) :=
  f.symm.continuousOn.measurable_piecewise continuousOn_const f.open_target.measurableSet

theorem measurableInverse_apply (f : OpenPartialHomeomorph ℂ ℂ) {x : ℂ}
    (hx : x ∈ f.source) : measurableInverse f (f x) = x := by
  classical
  simp [measurableInverse, f.map_source hx, f.left_inv hx]

/-- Image area localized to a compact source patch. This is finite, unlike
the image-area measure on the whole source near its boundary. -/
def imageMeasure (f : OpenPartialHomeomorph ℂ ℂ) (Q : Set ℂ) : Measure ℂ :=
  (volume.restrict (f '' Q)).map (measurableInverse f)

theorem imageMeasure_apply (f : OpenPartialHomeomorph ℂ ℂ) {Q E : Set ℂ}
    (hQ : Q ⊆ f.source) (hE : MeasurableSet E) (hEQ : E ⊆ Q) :
    imageMeasure f Q E = volume (f '' E) := by
  rw [imageMeasure, Measure.map_apply (measurable_measurableInverse f) hE,
    Measure.restrict_apply ((measurable_measurableInverse f) hE)]
  congr 1
  ext y
  constructor
  · rintro ⟨hy, z, hz, rfl⟩
    rw [mem_preimage, measurableInverse_apply f (hQ hz)] at hy
    exact ⟨z, hy, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, z, hEQ hz, rfl⟩
    simpa only [mem_preimage, measurableInverse_apply f (hQ (hEQ hz))] using hz

theorem isFiniteMeasure_imageMeasure (f : OpenPartialHomeomorph ℂ ℂ) {Q : Set ℂ}
    (hQ : IsCompact Q) (hsource : Q ⊆ f.source) : IsFiniteMeasure (imageMeasure f Q) := by
  have hfQ := hQ.image_of_continuousOn (f.continuousOn.mono hsource)
  haveI : IsFiniteMeasure (volume.restrict (f '' Q)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfQ.measure_lt_top⟩
  exact Measure.isFiniteMeasure_map _ _

/-- Finite upper image-area density on almost every center of a compact
patch. The statement is already localized to balls lying inside that patch. -/
theorem ae_eventually_image_volume_bound (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} (hQ : IsCompact Q) (hsource : Q ⊆ f.source) :
    ∀ᵐ x ∂(volume : Measure ℂ), ∃ M : ℝ≥0,
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), closedBall x r ⊆ Q →
        volume (f '' closedBall x r) ≤ (M : ℝ≥0∞) * volume (closedBall x r) := by
  let ν := imageMeasure f Q
  haveI : IsFiniteMeasure ν := isFiniteMeasure_imageMeasure f hQ hsource
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν volume, ν.rnDeriv_lt_top volume]
    with x hx hfin
  let M := (ν.rnDeriv volume x).toNNReal + 1
  have hM : ν.rnDeriv volume x < (M : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal (ne_of_lt hfin)]
    exact_mod_cast lt_add_one ((ν.rnDeriv volume x).toNNReal)
  refine ⟨M, ?_⟩
  have hevent := hx.eventually (gt_mem_nhds hM)
  filter_upwards [hevent, self_mem_nhdsWithin] with r hr hrpos hsub
  change 0 < r at hrpos
  have hvpos : 0 < volume (closedBall x r) := measure_closedBall_pos volume x hrpos
  have hvfin : volume (closedBall x r) ≠ ∞ := (isCompact_closedBall x r).measure_ne_top
  have hmul := (ENNReal.div_le_iff (ne_of_gt hvpos) hvfin).mp hr.le
  rw [imageMeasure_apply f hsource measurableSet_closedBall hsub] at hmul
  exact hmul

end CriticalFK.P29

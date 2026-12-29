import CriticalFK.P29CompactNull

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace CriticalFK.P29

theorem measurableSet_homeomorph_image (f : OpenPartialHomeomorph ℂ ℂ)
    {E : Set ℂ} (hE : MeasurableSet E) (hs : E ⊆ f.source) :
    MeasurableSet (f '' E) := by
  have heq : f '' E = f.target ∩ measurableInverse f ⁻¹' E := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨f.map_source (hs hx), ?_⟩
      simpa only [mem_preimage, measurableInverse_apply f (hs hx)] using hx
    · rintro ⟨hy, hEy⟩
      have hi : measurableInverse f y = f.symm y := by simp [measurableInverse, hy]
      rw [mem_preimage, hi] at hEy
      exact ⟨f.symm y, hEy, f.right_inv hy⟩
  rw [heq]
  exact f.open_target.measurableSet.inter ((measurable_measurableInverse f) hE)

/-- For a homeomorphism, inner regularity on the image reduces property (N)
to compact null sets in the source. -/
theorem lusinNOn_of_compact_null (f : OpenPartialHomeomorph ℂ ℂ)
    (h : ∀ E : Set ℂ, IsCompact E → E ⊆ f.source → volume E = 0 →
      volume (f '' E) = 0) : LusinNOn f f.source := by
  have hm : ∀ E : Set ℂ, MeasurableSet E → E ⊆ f.source → volume E = 0 →
      volume (f '' E) = 0 := by
    intro E hE hs hn
    rw [(measurableSet_homeomorph_image f hE hs).measure_eq_iSup_isCompact volume]
    simp only [ENNReal.iSup_eq_zero]
    intro T hTE hT
    have hTt : T ⊆ f.target := hTE.trans (by rintro _ ⟨x, hx, rfl⟩; exact f.map_source (hs hx))
    let L := f.symm '' T
    have hL : IsCompact L := hT.image_of_continuousOn (f.symm.continuousOn.mono hTt)
    have hLE : L ⊆ E := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hTE hy
      simpa only [f.left_inv (hs hx)] using hx
    have hLn := h L hL (hLE.trans hs) (measure_mono_null hLE hn)
    apply measure_mono_null _ hLn
    intro y hy
    exact ⟨f.symm y, ⟨y, hy, rfl⟩, f.right_inv (hTt hy)⟩
  intro E hs hn
  let T := toMeasurable volume E ∩ f.source
  have hT : MeasurableSet T := (measurableSet_toMeasurable volume E).inter f.open_source.measurableSet
  have hET : E ⊆ T := subset_inter (subset_toMeasurable volume E) hs
  have hTn : volume T = 0 := measure_mono_null inter_subset_left
    (by simpa only [measure_toMeasurable] using hn)
  exact measure_mono_null (image_mono hET) (hm T hT inter_subset_right hTn)

/-- The two-radius metric condition implies Lusin's property (N). -/
theorem lusinN_of_quarter_bound (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ z ∈ f.source, S16.quarterEccentricity f z ≤ (K : ℝ≥0∞)) :
    LusinNOn f f.source := by
  apply lusinNOn_of_compact_null f
  intro E hE hs hn
  exact compact_image_null_of_quarter_bound f K h hE hs hn

end CriticalFK.P29

import CriticalFK.P29Definitions
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.OpenPartialHomeomorph.Basic

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- The circle maximum exists when the circle lies in the continuity domain. -/
theorem outerRadius_attained {f : ℂ → ℂ} {x : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (sphere x r)) :
    ∃ y ∈ sphere x r, S16.outerRadius f x r = ENNReal.ofReal (dist (f y) (f x)) := by
  obtain ⟨y, hy, hmax⟩ := (isCompact_sphere x r).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hr)
    (continuous_dist.comp_continuousOn (hf.prodMk continuousOn_const))
  refine ⟨y, hy, le_antisymm ?_ ?_⟩
  · exact iSup_le fun z => ENNReal.ofReal_le_ofReal (hmax z.property)
  · exact le_iSup_of_le ⟨y, hy⟩ le_rfl

/-- The circle minimum exists, including at radius zero. -/
theorem innerRadius_attained {f : ℂ → ℂ} {x : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (sphere x r)) :
    ∃ y ∈ sphere x r, S16.innerRadius f x r = ENNReal.ofReal (dist (f y) (f x)) := by
  obtain ⟨y, hy, hmin⟩ := (isCompact_sphere x r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr)
    (continuous_dist.comp_continuousOn (hf.prodMk continuousOn_const))
  refine ⟨y, hy, le_antisymm ?_ ?_⟩
  · exact iInf_le_of_le ⟨y, hy⟩ le_rfl
  · exact le_iInf fun z => ENNReal.ofReal_le_ofReal (hmin z.property)

theorem innerRadius_pos_lt_top (f : OpenPartialHomeomorph ℂ ℂ) {x : ℂ} {r : ℝ}
    (hx : x ∈ f.source) (hr : 0 < r) (hs : sphere x r ⊆ f.source) :
    0 < S16.innerRadius f x r ∧ S16.innerRadius f x r < ∞ := by
  obtain ⟨y, hy, heq⟩ := innerRadius_attained hr.le (f.continuousOn.mono hs)
  rw [heq]
  refine ⟨ENNReal.ofReal_pos.mpr (dist_pos.mpr ?_), ENNReal.ofReal_lt_top⟩
  intro h
  have hyx := f.injOn (hs hy) hx h
  have hdist := mem_sphere.mp hy
  rw [hyx, dist_self] at hdist
  linarith

theorem outerRadius_lt_top (f : OpenPartialHomeomorph ℂ ℂ) {x : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hs : sphere x r ⊆ f.source) : S16.outerRadius f x r < ∞ := by
  obtain ⟨y, _, heq⟩ := outerRadius_attained hr (f.continuousOn.mono hs)
  rw [heq]
  exact ENNReal.ofReal_lt_top

/-- The finite-scale to limsup implication also holds without regularity
assumptions, by the complete-lattice division convention. -/
theorem quarter_bound_of_eventual {f : ℂ → ℂ} {U : Set ℂ} {K : ℝ≥0∞}
    (h : S16.HasQuarterBound f U K) :
    ∀ x ∈ U, S16.quarterEccentricity f x ≤ K := by
  intro x hx
  obtain ⟨δ, hδ, h⟩ := h x hx
  apply Filter.limsup_le_of_le (by isBoundedDefault)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < δ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  filter_upwards [self_mem_nhdsWithin,
    hsmall] with r hr hrδ
  exact ENNReal.div_le_of_le_mul (h r hr hrδ)

theorem quarter_bound (f : OpenPartialHomeomorph ℂ ℂ) (U : Set ℂ) (K : ℝ≥0)
    (_hU : U ⊆ f.source) (h : S16.HasQuarterBound f U K) :
    ∀ x ∈ U, S16.quarterEccentricity f x ≤ (K : ℝ≥0∞) :=
  quarter_bound_of_eventual h

end CriticalFK.P29

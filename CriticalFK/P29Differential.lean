import CriticalFK.P29Radii
import Mathlib.Analysis.Calculus.LineDeriv.Basic

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- Strict enlargement of the limsup bound gives the eventual finite-scale
inequality. The positivity of the inner radius is supplied by the homeomorphism. -/
theorem eventual_quarter_bound (f : OpenPartialHomeomorph ℂ ℂ) {x : ℂ}
    (hx : x ∈ f.source) {K H : ℝ≥0}
    (h : S16.quarterEccentricity f x ≤ (K : ℝ≥0∞)) (hKH : K < H) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      S16.outerRadius f x (r / 4) ≤ (H : ℝ≥0∞) * S16.innerRadius f x r := by
  have hlim : ∀ᶠ r : ℝ in 𝓝[>] 0,
      S16.outerRadius f x (r / 4) / S16.innerRadius f x r < (H : ℝ≥0∞) :=
    eventually_lt_of_limsup_lt (h.trans_lt (by exact_mod_cast hKH))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp f.open_source x hx
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < δ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  filter_upwards [hlim, self_mem_nhdsWithin, hsmall] with r hlim hr hrδ
  have hs : sphere x r ⊆ f.source := fun y hy =>
    hball (by simpa only [mem_ball, mem_sphere.mp hy] using hrδ)
  obtain ⟨hpos, hfin⟩ := innerRadius_pos_lt_top f hx hr hs
  exact (ENNReal.div_le_iff (ne_of_gt hpos) (ne_of_lt hfin)).mp hlim.le

/-- Comparison of two selected points on the circles in an eventual
quarter-radius bound. -/
theorem sphere_pair_dist_le {f : ℂ → ℂ} {x u v : ℂ} {r : ℝ} {H : ℝ≥0}
    (hu : u ∈ sphere x (r / 4)) (hv : v ∈ sphere x r)
    (h : S16.outerRadius f x (r / 4) ≤
      (H : ℝ≥0∞) * S16.innerRadius f x r) :
    dist (f u) (f x) ≤ (H : ℝ) * dist (f v) (f x) := by
  have h' : ENNReal.ofReal (dist (f u) (f x)) ≤
      (H : ℝ≥0∞) * ENNReal.ofReal (dist (f v) (f x)) :=
    (le_iSup_of_le ⟨u, hu⟩ le_rfl).trans
      (h.trans (mul_le_mul' le_rfl (iInf_le_of_le ⟨v, hv⟩ le_rfl)))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul H.coe_nonneg] at h'
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg H.coe_nonneg dist_nonneg)).mp h'

/-- At a classical differentiability point the quarter-radius condition
compares every pair of unit directional derivatives. -/
theorem differential_direction_bound (f : OpenPartialHomeomorph ℂ ℂ) {x : ℂ}
    (hx : x ∈ f.source) {K H : ℝ≥0}
    (h : S16.quarterEccentricity f x ≤ (K : ℝ≥0∞)) (hKH : K < H)
    {A : ℂ →L[ℝ] ℂ} (hd : HasFDerivAt f A x) {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖A u‖ ≤ 4 * (H : ℝ) * ‖A v‖ := by
  have ht₁ := (hd.hasLineDerivAt ((1 / 4 : ℝ) • u)).tendsto_slope_zero_right.norm
  have ht₂ := (hd.hasLineDerivAt v).tendsto_slope_zero_right.norm
  have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      ‖r⁻¹ • (f (x + r • ((1 / 4 : ℝ) • u)) - f x)‖ ≤
        (H : ℝ) * ‖r⁻¹ • (f (x + r • v) - f x)‖ := by
    filter_upwards [eventual_quarter_bound f hx h hKH, self_mem_nhdsWithin]
      with r hr hrpos
    change 0 < r at hrpos
    have hu' : x + r • ((1 / 4 : ℝ) • u) ∈ sphere x (r / 4) := by
      simp [mem_sphere, dist_eq_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos hrpos, hu, div_eq_mul_inv]
    have hv' : x + r • v ∈ sphere x r := by
      simp [mem_sphere, dist_eq_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos hrpos, hv]
    have hp := sphere_pair_dist_le hu' hv' hr
    simpa only [norm_smul, Real.norm_eq_abs, dist_eq_norm, mul_left_comm] using
      mul_le_mul_of_nonneg_left hp (abs_nonneg r⁻¹)
  have hlim := le_of_tendsto_of_tendsto ht₁ (tendsto_const_nhds.mul ht₂) hev
  simp only [map_smul, norm_smul, Real.norm_eq_abs] at hlim
  norm_num at hlim
  linarith

end CriticalFK.P29

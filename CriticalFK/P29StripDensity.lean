import CriticalFK.P29ImageMeasure

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- Almost every horizontal line has finite upper transverse density for
any finite planar measure. No absolute continuity of that measure is assumed. -/
theorem ae_eventually_strip_measure_bound (μ : Measure ℂ) [IsFiniteMeasure μ] :
    ∀ᵐ y ∂(volume : Measure ℝ), ∃ M : ℝ≥0,
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        μ {z | dist z.im y ≤ r} ≤ (M : ℝ≥0∞) * ENNReal.ofReal r := by
  let ν : Measure ℝ := μ.map Complex.im
  haveI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν volume, ν.rnDeriv_lt_top volume]
    with y hy hfin
  let D : ℝ≥0 := (ν.rnDeriv volume y).toNNReal + 1
  have hD : ν.rnDeriv volume y < (D : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal (ne_of_lt hfin)]
    exact_mod_cast lt_add_one ((ν.rnDeriv volume y).toNNReal)
  refine ⟨2 * D, ?_⟩
  filter_upwards [hy.eventually (gt_mem_nhds hD), self_mem_nhdsWithin]
    with r hr hrpos
  change 0 < r at hrpos
  have hvpos := measure_closedBall_pos (volume : Measure ℝ) y hrpos
  have hvfin := (isCompact_closedBall y r).measure_ne_top (μ := (volume : Measure ℝ))
  have hh := (ENNReal.div_le_iff (ne_of_gt hvpos) hvfin).mp hr.le
  rw [show ν = μ.map Complex.im from rfl,
    Measure.map_apply Complex.continuous_im.measurable measurableSet_closedBall] at hh
  have heq : volume (closedBall y r) = (2 : ℝ≥0∞) * ENNReal.ofReal r := by
    rw [Real.closedBall_eq_Icc, Real.volume_Icc,
      show y + r - (y - r) = 2 * r by ring,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [heq] at hh
  change μ {z | dist z.im y ≤ r} ≤ (D : ℝ≥0∞) * (2 * ENNReal.ofReal r) at hh
  simpa only [ENNReal.coe_mul,
    ENNReal.coe_ofNat, mul_assoc, mul_comm, mul_left_comm] using hh

end CriticalFK.P29

import CriticalFK.P29ImageMeasure

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- A planar density point has no holes whose radius is a fixed proportion
of their distance from the point. The conclusion is uniform in direction. -/
theorem eventually_near_set_of_density_compl_zero {s : Set ℂ} {x : ℂ}
    (h : Tendsto (fun r : ℝ => volume (sᶜ ∩ closedBall x r) /
      volume (closedBall x r)) (𝓝[>] 0) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y ∈ sphere x r,
      ∃ z ∈ s, dist z y < ε * r := by
  have ht : 0 < ENNReal.ofReal (ε ^ 2 / 8) := by positivity
  have hsmall := h.eventually (Iio_mem_nhds ht)
  have htwice := eventually_nhdsGT_zero_mul_left (by norm_num : 0 < (2 : ℝ)) hsmall
  filter_upwards [htwice, self_mem_nhdsWithin] with r hr hrpos
  change 0 < r at hrpos
  intro y hy
  by_contra hn
  push Not at hn
  have hsub : ball y (ε * r) ⊆ sᶜ ∩ closedBall x (2 * r) := by
    intro z hz
    refine ⟨fun hzs => (hn z hzs).not_gt hz, ?_⟩
    have hzy : dist z y < ε * r := hz
    have hyx : dist y x = r := mem_sphere.mp hy
    have hεr : ε * r ≤ r := by nlinarith
    exact mem_closedBall.mpr (by linarith [dist_triangle z y x])
  have hden : volume (closedBall x (2 * r)) ≠ 0 :=
    ne_of_gt (measure_closedBall_pos volume x (by positivity))
  have hdenfin : volume (closedBall x (2 * r)) ≠ ⊤ :=
    (isCompact_closedBall x (2 * r)).measure_ne_top
  have hm : volume (ball y (ε * r)) <
      ENNReal.ofReal (ε ^ 2 / 8) * volume (closedBall x (2 * r)) :=
    (measure_mono hsub).trans_lt ((ENNReal.div_lt_iff (Or.inl hden)
      (Or.inl hdenfin)).mp hr)
  rw [Complex.volume_ball, Complex.volume_closedBall] at hm
  have hmreal := (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mpr hm
  have hεr : 0 ≤ ε * r := by positivity
  have h2r : 0 ≤ 2 * r := by positivity
  have hεsq : 0 ≤ ε ^ 2 / 8 := by positivity
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal hεr, ENNReal.toReal_ofReal h2r,
    ENNReal.toReal_ofReal hεsq, NNReal.coe_real_pi] at hmreal
  have hp : 0 < ε ^ 2 * r ^ 2 * Real.pi := by positivity
  nlinarith

end CriticalFK.P29

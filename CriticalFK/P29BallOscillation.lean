import CriticalFK.P29PointwiseSlope

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- For a homeomorphism, the maximum displacement on a closed disk is
attained on its boundary. Openness rules out an interior maximum. -/
theorem closedBall_displacement_le_outerRadius (f : OpenPartialHomeomorph ℂ ℂ)
    {x y : ℂ} {r : ℝ} (hr : 0 < r) (hsource : closedBall x r ⊆ f.source)
    (hy : y ∈ closedBall x r) :
    ENNReal.ofReal (dist (f y) (f x)) ≤ S16.outerRadius f x r := by
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall x r).exists_isMaxOn
    ⟨x, mem_closedBall_self hr.le⟩
    (continuous_dist.comp_continuousOn
      ((f.continuousOn.mono hsource).prodMk continuousOn_const))
  have hzs : z ∈ sphere x r := by
    rw [mem_sphere]
    apply le_antisymm (mem_closedBall.mp hz)
    by_contra hn
    have hzball : z ∈ ball x r := mem_ball.mpr (lt_of_not_ge hn)
    have hopen : IsOpen (f '' ball x r) :=
      f.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hsource)
    have hsub : f '' ball x r ⊆ closedBall (f x) (dist (f z) (f x)) := by
      rintro w ⟨u, hu, rfl⟩
      exact hmax (ball_subset_closedBall hu)
    have hint := (hopen.subset_interior_iff.mpr hsub) (mem_image_of_mem f hzball)
    rw [interior_closedBall'] at hint
    exact (lt_irrefl _) (mem_ball.mp hint)
  exact (ENNReal.ofReal_le_ofReal (hmax hy)).trans
    (le_iSup_of_le ⟨z, hzs⟩ le_rfl)

/-- The two-radius bound controls the entire inner disk, not just its circle. -/
theorem quarter_closedBall_displacement_le (f : OpenPartialHomeomorph ℂ ℂ)
    {x y : ℂ} {r : ℝ} {H : ℝ≥0} (hr : 0 < r)
    (hsource : closedBall x r ⊆ f.source) (hy : y ∈ closedBall x (r / 4))
    (hmetric : S16.outerRadius f x (r / 4) ≤
      (H : ℝ≥0∞) * S16.innerRadius f x r) :
    dist (f y) (f x) ≤ (H : ℝ) * (S16.innerRadius f x r).toReal := by
  have hx : x ∈ f.source := hsource (mem_closedBall_self hr.le)
  have hfin := (innerRadius_pos_lt_top f hx hr
    (sphere_subset_closedBall.trans hsource)).2.ne
  have h := (closedBall_displacement_le_outerRadius f (by positivity)
    ((closedBall_subset_closedBall (by linarith : r / 4 ≤ r)).trans hsource) hy).trans hmetric
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) h
  simpa only [ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_mul,
    ENNReal.coe_toReal] using hh

/-- A convenient real form of the disk area lower bound. -/
theorem innerRadius_sq_le_image_area (f : OpenPartialHomeomorph ℂ ℂ)
    {x : ℂ} {r : ℝ} (hr : 0 < r) (hsource : closedBall x r ⊆ f.source) :
    Real.pi * (S16.innerRadius f x r).toReal ^ 2 ≤
      (volume (f '' closedBall x r)).toReal := by
  have hfin : volume (f '' closedBall x r) ≠ ⊤ :=
    ((isCompact_closedBall x r).image_of_continuousOn
      (f.continuousOn.mono hsource)).measure_ne_top
  have hm := measure_mono (μ := (volume : Measure ℂ))
    ((ball_innerRadius_subset_image_ball f hr hsource).trans
    (image_mono ball_subset_closedBall))
  have hh := ENNReal.toReal_mono hfin hm
  rw [Complex.volume_ball] at hh
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ENNReal.coe_toReal,
    NNReal.coe_real_pi, mul_comm] using hh

end CriticalFK.P29

import CriticalFK.P29EnergySlices
import CriticalFK.P29RadialVerticalAC
import CriticalFK.P29RadialSlope

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- Fubini and the one-dimensional energy inequality give simultaneous bounds
for all increments on almost every horizontal or vertical slice. -/
theorem radial_ae_line_energy_increments (f : OpenPartialHomeomorph ℂ ℂ) {A : ℝ}
    (hA : 1 ≤ A) (H : ℝ≥0) (h : RadialControl f f.source A H)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hs : closedBall c (6 * r) ⊆ f.source)
    {F : ℂ → ℝ} (hF : Integrable F) (hF0 : ∀ z, 0 ≤ F z)
    (hFd : ∀ z ∈ closedBall c (4 * r), ‖fderiv ℝ f z‖ ^ 2 ≤ F z)
    (i : Fin 2) :
    ∀ᵐ y ∂(volume : Measure ℝ),
      y ∈ Icc (transverse i c - 2 * r) (transverse i c + 2 * r) →
      ∀ u ∈ Icc (coordinate i c - 2 * r) (coordinate i c + 2 * r),
      ∀ v ∈ Icc (coordinate i c - 2 * r) (coordinate i c + 2 * r),
      dist (f (coordinateLine i y u)) (f (coordinateLine i y v)) ^ 2 ≤
        dist u v * ∫ x : ℝ, F (coordinateLine i y x) := by
  let Q := closedBall c (5 * r)
  have hQsource : Q ⊆ f.source :=
    (closedBall_subset_closedBall (by linarith : 5 * r ≤ 6 * r)).trans hs
  have hd := ae_differentiableAt_of_radialControl f hA H.coe_nonneg h
  rw [ae_restrict_iff' f.open_source.measurableSet] at hd
  filter_upwards [radial_ae_absolutelyContinuous_coordinate f (isCompact_closedBall c (5 * r))
    hQsource hA H h hr (closedBall_patch_buffer f hs) i,
    ae_complex_coordinate i hd, ae_integrable_complex_coordinate i hF] with y hyAC hyd hyF
  intro hy u hu v hv
  let a := min u v
  let b := max u v
  have hab : a ≤ b := min_le_max
  have hsub : Icc a b ⊆ Icc (coordinate i c - 2 * r) (coordinate i c + 2 * r) :=
    Icc_subset_Icc (le_min hu.1 hv.1) (max_le hu.2 hv.2)
  have hballs : ∀ x ∈ uIcc a b, closedBall (coordinateLine i y x) r ⊆ Q := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact coordinateLine_ball_buffer i hy (hsub hx)
  let g : ℝ → ℂ := fun x => fderiv ℝ f (coordinateLine i y x) (coordinateVector i)
  have hgm : Measurable g := (measurable_fderiv_apply_const ℝ f (coordinateVector i)).comp
    (coordinateLine_contDiff i y).continuous.measurable
  have hbound : ∀ x ∈ uIoc a b, ‖g x‖ ^ 2 ≤ F (coordinateLine i y x) := by
    intro x hx
    have hx' : x ∈ Icc a b := by simpa [uIcc_of_le hab] using uIoc_subset_uIcc hx
    have hh := (fderiv ℝ f (coordinateLine i y x)).le_opNorm (coordinateVector i)
    simp only [norm_coordinateVector, mul_one] at hh
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
      (hFd _ (coordinateLine_mem_closedBall i hy (hsub hx')))
  have h2 : IntegrableOn (fun x => ‖g x‖ ^ 2) (uIoc a b) := by
    apply hyF.integrableOn.mono' (hgm.norm.pow_const 2).aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_uIoc).mpr
    exact Eventually.of_forall fun x hx => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖g x‖))] using hbound x hx
  have hg : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIoc a b →
      HasDerivAt (fun t => f (coordinateLine i y t)) (g x) x := by
    filter_upwards [hyd] with x hxd hx
    exact (hxd (hQsource (hballs x (uIoc_subset_uIcc hx)
      (mem_closedBall_self hr.le)))).hasFDerivAt.comp_hasDerivAt x
      (coordinateLine_hasDerivAt i y x)
  have he := dist_sq_le_interval_energy (c := v) (d := u)
    (hyAC a b hballs) hg hgm.aestronglyMeasurable h2
    (by rw [uIcc_of_le hab]; exact ⟨min_le_right _ _, le_max_right _ _⟩)
    (by rw [uIcc_of_le hab]; exact ⟨min_le_left _ _, le_max_left _ _⟩)
  have hlen : max a b - min a b = dist u v := by
    rw [max_eq_right hab, min_eq_left hab]
    simpa only [a, b, Real.dist_eq, abs_sub_comm] using max_sub_min_eq_abs u v
  rw [hlen] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  exact (setIntegral_mono_ae_restrict h2 hyF.integrableOn
    ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall hbound))).trans
    (setIntegral_le_integral hyF (Eventually.of_forall fun x => hF0 _))

end CriticalFK.P29

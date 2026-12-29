import CriticalFK.P29LineEnergy
import CriticalFK.P29PatchGeometry
import CriticalFK.P29Differentiability

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

@[simp] theorem norm_coordinateVector (i : Fin 2) : ‖coordinateVector i‖ = 1 := by
  fin_cases i <;> simp [coordinateVector]

theorem coordinateLine_mem_closedBall {c : ℂ} {r y x : ℝ} (i : Fin 2)
    (hy : y ∈ Icc (transverse i c - 2 * r) (transverse i c + 2 * r))
    (hx : x ∈ Icc (coordinate i c - 2 * r) (coordinate i c + 2 * r)) :
    coordinateLine i y x ∈ closedBall c (4 * r) := by
  have hx' : dist x (coordinate i c) ≤ 2 * r := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hy' : dist y (transverse i c) ≤ 2 * r := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hy.1, hy.2]
  exact (coordinateLine_dist_le i y x c).trans (by linarith)

/-- Fubini and the one-dimensional energy inequality give simultaneous bounds
for all increments on almost every horizontal or vertical slice. -/
theorem ae_line_energy_on_patch (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ z ∈ f.source, S16.quarterEccentricity f z ≤ (K : ℝ≥0∞))
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hs : closedBall c (6 * r) ⊆ f.source)
    {F : ℂ → ℝ} (hF : Integrable F) (hF0 : ∀ z, 0 ≤ F z)
    (hFd : ∀ z ∈ closedBall c (4 * r), ‖fderiv ℝ f z‖ ^ 2 ≤ F z)
    (i : Fin 2) :
    ∀ᵐ y ∂(volume : Measure ℝ),
      y ∈ Icc (transverse i c - 2 * r) (transverse i c + 2 * r) →
      ∀ u ∈ Icc (coordinate i c - 2 * r) (coordinate i c + 2 * r),
      ∀ v ∈ Icc (coordinate i c - 2 * r) (coordinate i c + 2 * r),
      dist (f (coordinateLine i y u)) (f (coordinateLine i y v)) ^ 2 ≤
        4 * r * ∫ x : ℝ, F (coordinateLine i y x) := by
  let Q := closedBall c (5 * r)
  have hQsource : Q ⊆ f.source :=
    (closedBall_subset_closedBall (by linarith : 5 * r ≤ 6 * r)).trans hs
  have hd := ae_differentiableAt_of_quarter_bound f K h
  rw [ae_restrict_iff' f.open_source.measurableSet] at hd
  filter_upwards [ae_absolutelyContinuous_coordinate f (isCompact_closedBall c (5 * r))
    hQsource h hr (closedBall_patch_buffer f hs) i,
    ae_complex_coordinate i hd, ae_integrable_complex_coordinate i hF] with y hyAC hyd hyF
  intro hy u hu v hv
  let a := coordinate i c - 2 * r
  let b := coordinate i c + 2 * r
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hballs : ∀ x ∈ uIcc a b, closedBall (coordinateLine i y x) r ⊆ Q := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact coordinateLine_ball_buffer i hy hx
  let g : ℝ → ℂ := fun x => fderiv ℝ f (coordinateLine i y x) (coordinateVector i)
  have hgm : Measurable g := (measurable_fderiv_apply_const ℝ f (coordinateVector i)).comp
    (coordinateLine_contDiff i y).continuous.measurable
  have hbound : ∀ x ∈ uIoc a b, ‖g x‖ ^ 2 ≤ F (coordinateLine i y x) := by
    intro x hx
    have hx' : x ∈ Icc a b := by simpa [uIcc_of_le hab] using uIoc_subset_uIcc hx
    have hh := (fderiv ℝ f (coordinateLine i y x)).le_opNorm (coordinateVector i)
    simp only [norm_coordinateVector, mul_one] at hh
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
      (hFd _ (coordinateLine_mem_closedBall i hy hx'))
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
    (by rw [uIcc_of_le hab]; exact hv) (by rw [uIcc_of_le hab]; exact hu)
  have hlen : max a b - min a b = 4 * r := by
    rw [max_eq_right hab, min_eq_left hab]
    dsimp [a, b]
    ring
  rw [hlen] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (setIntegral_mono_ae_restrict h2 hyF.integrableOn
    ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall hbound))).trans
    (setIntegral_le_integral hyF (Eventually.of_forall fun x => hF0 _))

end CriticalFK.P29

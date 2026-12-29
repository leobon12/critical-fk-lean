import CriticalFK.P29Stepanov
import CriticalFK.P29Energy

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- Countable localization from compact patches to an arbitrary planar open set. -/
theorem ae_on_open_of_ae_on_compact {U : Set ℂ} (hU : IsOpen U) {P : ℂ → Prop}
    (h : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ U →
      ∀ᵐ x ∂(volume : Measure ℂ), x ∈ interior Q → P x) :
    ∀ᵐ x ∂(volume : Measure ℂ), x ∈ U → P x := by
  have hex : ∀ x : U, ∃ r > (0 : ℝ), closedBall (x : ℂ) r ⊆ U := by
    intro x
    obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.mp hU x x.property
    refine ⟨η / 2, by positivity, fun y hy => hηU ?_⟩
    exact (mem_closedBall.mp hy).trans_lt (by linarith)
  choose r hr hrU using hex
  let V : U → Set ℂ := fun x => ball (x : ℂ) (r x)
  obtain ⟨T, hT, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable V
    (fun _ => isOpen_ball)
  haveI : Countable T := hT.to_subtype
  have ha : ∀ i : T, ∀ᵐ x ∂(volume : Measure ℂ), x ∈ V i.val → P x := by
    intro i
    filter_upwards [h (closedBall (i.val : ℂ) (r i.val))
      (isCompact_closedBall _ _) (hrU i.val)] with x hx hxi
    exact hx ((isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall) hxi)
  filter_upwards [ae_all_iff.mpr ha] with x hx hxU
  have hmem : x ∈ ⋃ i : U, V i :=
    mem_iUnion.mpr ⟨⟨x, hxU⟩, mem_ball_self (hr _)⟩
  rw [← hcover] at hmem
  obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
  obtain ⟨hiT, hxi⟩ := mem_iUnion.mp hi
  exact hx ⟨i, hiT⟩ hxi

/-- Almost-everywhere ordinary differentiability follows from the metric
hypothesis alone, by image-measure differentiation and the planar Stepanov lemma. -/
theorem ae_differentiableAt_of_quarter_bound (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ x ∈ f.source, S16.quarterEccentricity f x ≤ (K : ℝ≥0∞)) :
    ∀ᵐ x ∂volume.restrict f.source, DifferentiableAt ℝ f x := by
  rw [ae_restrict_iff' f.open_source.measurableSet]
  exact ae_on_open_of_ae_on_compact f.open_source
    (fun Q hQ hQU => ae_differentiableAt_on_compact f K h hQ hQU)

/-- The differential inequality and local square-integrability are available
before the absolute-continuity-on-lines step. -/
theorem differential_and_energy_of_quarter_bound (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ x ∈ f.source, S16.quarterEccentricity f x ≤ (K : ℝ≥0∞)) :
    (∀ᵐ x ∂volume.restrict f.source, DifferentiableAt ℝ f x ∧
      ‖fderiv ℝ f x‖ ^ 2 ≤ (4 * ((K : ℝ) + 1)) *
        |(S16.differentialMatrix (fderiv ℝ f x)).det|) ∧
    (∀ Q : Set ℂ, IsCompact Q → Q ⊆ f.source →
      IntegrableOn (fun x => ‖fderiv ℝ f x‖ ^ 2) Q volume) := by
  refine ⟨?_, fun Q hQ hQU => integrableOn_sq_norm_fderiv f K h hQ hQU⟩
  filter_upwards [ae_differentiableAt_of_quarter_bound f K h,
    ae_restrict_mem f.open_source.measurableSet] with x hd hx
  exact ⟨hd, fderiv_distortion_bound f hx (h x hx)⟩

end CriticalFK.P29

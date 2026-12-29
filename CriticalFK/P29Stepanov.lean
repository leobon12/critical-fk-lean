import CriticalFK.P29StepanovTransfer
import CriticalFK.P29PointwiseSlope

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- Points with a uniform bound to all other points in a fixed compact patch. -/
def centerSet (f : ℂ → ℂ) (Q : Set ℂ) (n : ℕ) : Set ℂ :=
  {x ∈ Q | ∀ y ∈ Q, dist (f y) (f x) ≤ (n : ℝ) * dist y x}

theorem isClosed_centerSet {f : ℂ → ℂ} {Q : Set ℂ}
    (hQ : IsClosed Q) (hf : ContinuousOn f Q) (n : ℕ) :
    IsClosed (centerSet f Q n) := by
  apply isClosed_of_closure_subset
  intro x hx
  have hsub : centerSet f Q n ⊆ Q := fun _ hz => hz.1
  have hxQ : x ∈ Q := closure_minimal hsub hQ hx
  refine ⟨hxQ, fun y hy => ?_⟩
  have hclosed : IsClosed {z ∈ Q | dist (f y) (f z) ≤ (n : ℝ) * dist y z} :=
    hQ.isClosed_le (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hf))
      (continuousOn_const.mul
        (continuous_dist.comp_continuousOn (continuousOn_const.prodMk continuousOn_id)))
  have hs : centerSet f Q n ⊆ {z ∈ Q | dist (f y) (f z) ≤ (n : ℝ) * dist y z} :=
    fun z hz => ⟨hz.1, hz.2 y hy⟩
  exact (closure_minimal hs hclosed hx).2

theorem mem_centerSet_of_pointwise_lipschitz {f : ℂ → ℂ} {Q : Set ℂ}
    (hQ : IsCompact Q) (hf : ContinuousOn f Q) {x : ℂ} (hx : x ∈ Q)
    (h : ∃ C : ℝ≥0, ∃ δ > (0 : ℝ), ∀ y : ℂ, dist y x < δ →
      dist (f y) (f x) ≤ (C : ℝ) * dist y x) :
    ∃ n : ℕ, x ∈ centerSet f Q n := by
  obtain ⟨C, δ, hδ, hlocal⟩ := h
  obtain ⟨B, hB⟩ := Metric.isBounded_iff.mp (hQ.image_of_continuousOn hf).isBounded
  obtain ⟨n, hn⟩ := exists_nat_gt (max (C : ℝ) (B / δ))
  refine ⟨n, hx, fun y hy => ?_⟩
  have hCn : (C : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hn.le
  by_cases hnear : dist y x < δ
  · exact (hlocal y hnear).trans (mul_le_mul_of_nonneg_right hCn dist_nonneg)
  have hfar : δ ≤ dist y x := le_of_not_gt hnear
  have hBn : B ≤ (n : ℝ) * δ :=
    (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hn.le)
  exact (hB (mem_image_of_mem f hy) (mem_image_of_mem f hx)).trans
    (hBn.trans (mul_le_mul_of_nonneg_left hfar (Nat.cast_nonneg n)))

/-- The planar Stepanov theorem on a compact patch. Continuity and a finite
upper pointwise Lipschitz bound almost everywhere suffice. -/
theorem ae_differentiableAt_of_ae_pointwise_lipschitz
    {f : ℂ → ℂ} {Q : Set ℂ} (hQ : IsCompact Q) (hf : ContinuousOn f Q)
    (h : ∀ᵐ x ∂(volume : Measure ℂ), x ∈ interior Q →
      ∃ C : ℝ≥0, ∃ δ > (0 : ℝ), ∀ y : ℂ, dist y x < δ →
        dist (f y) (f x) ≤ (C : ℝ) * dist y x) :
    ∀ᵐ x ∂(volume : Measure ℂ), x ∈ interior Q → DifferentiableAt ℝ f x := by
  have ha : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure ℂ),
      x ∈ centerSet f Q n → x ∈ interior Q → DifferentiableAt ℝ f x := by
    intro n
    exact ae_differentiableAt_on_center_set
      (isClosed_centerSet hQ.isClosed hf n).measurableSet
      (fun _ hz => hz.1) (C := (n : ℝ≥0)) (fun z hz y hy => hz.2 y hy)
  filter_upwards [h, ae_all_iff.mpr ha] with x hx hall hxQ
  obtain ⟨n, hn⟩ := mem_centerSet_of_pointwise_lipschitz hQ hf
    (interior_subset hxQ) (hx hxQ)
  exact hall n hn hxQ

theorem ae_differentiableAt_on_compact (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ x ∈ f.source, S16.quarterEccentricity f x ≤ (K : ℝ≥0∞))
    {Q : Set ℂ} (hQ : IsCompact Q) (hsource : Q ⊆ f.source) :
    ∀ᵐ x ∂(volume : Measure ℂ), x ∈ interior Q → DifferentiableAt ℝ f x :=
  ae_differentiableAt_of_ae_pointwise_lipschitz hQ (f.continuousOn.mono hsource)
    (ae_pointwise_lipschitz_on_compact f K h hQ hsource)

end CriticalFK.P29

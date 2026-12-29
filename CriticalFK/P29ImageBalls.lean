import CriticalFK.P29Radii
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Connected.Basic

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- The image of a disk contains every concentric disk avoiding the image
of its boundary. The proof uses only compactness and connectedness. -/
theorem ball_subset_image_ball_of_boundary_bound (f : OpenPartialHomeomorph ℂ ℂ)
    {x : ℂ} {r s : ℝ} (hr : 0 < r)
    (hsource : closedBall x r ⊆ f.source)
    (hs : ∀ y ∈ sphere x r, s ≤ dist (f y) (f x)) :
    ball (f x) s ⊆ f '' ball x r := by
  by_cases hspos : 0 < s
  · have hopen : IsOpen (f '' ball x r) :=
      f.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hsource)
    have hclosed : IsClosed (f '' closedBall x r) :=
      ((isCompact_closedBall x r).image_of_continuousOn
        (f.continuousOn.mono hsource)).isClosed
    have hcl : closure (f '' ball x r) ⊆ f '' closedBall x r :=
      closure_minimal (image_mono ball_subset_closedBall) hclosed
    apply isPreconnected_ball.subset_of_closure_inter_subset hopen
      ⟨f x, mem_ball_self hspos, ⟨x, mem_ball_self hr, rfl⟩⟩
    rintro y ⟨hy, hys⟩
    obtain ⟨z, hz, rfl⟩ := hcl hy
    refine ⟨z, ?_, rfl⟩
    rw [mem_ball]
    apply lt_of_le_of_ne (mem_closedBall.mp hz)
    intro heq
    exact (not_le_of_gt (mem_ball.mp hys)) (hs z (mem_sphere.mpr heq))
  · simp only [not_lt] at hspos
    rw [ball_eq_empty.mpr hspos]
    exact empty_subset _

theorem ball_innerRadius_subset_image_ball (f : OpenPartialHomeomorph ℂ ℂ)
    {x : ℂ} {r : ℝ} (hr : 0 < r) (hsource : closedBall x r ⊆ f.source) :
    ball (f x) (S16.innerRadius f x r).toReal ⊆ f '' ball x r := by
  apply ball_subset_image_ball_of_boundary_bound f hr hsource
  intro y hy
  have hle : S16.innerRadius f x r ≤ ENNReal.ofReal (dist (f y) (f x)) :=
    iInf_le_of_le ⟨y, hy⟩ le_rfl
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal dist_nonneg)

end CriticalFK.P29

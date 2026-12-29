import CriticalFK.P61BoundaryBasic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary

theorem disjoint_disks_in_open {V : Set ℝ} (hV : IsOpen V) (hVn : V.Nonempty)
    (m : ℕ) : ∃ (c : Fin m → ℝ) (s : Fin m → ℝ),
    (∀ i, 0 < s i ∧ Metric.closedBall (c i) (s i) ⊆ V) ∧
    Pairwise (fun i j => Disjoint (Metric.ball (c i) (s i))
      (Metric.ball (c j) (s j))) := by
  obtain ⟨x, hx⟩ := hVn
  have hi : V.Infinite := infinite_of_mem_nhds x (hV.mem_nhds hx)
  let e := hi.natEmbedding V
  let c : Fin m → ℝ := fun i => e i
  have hc : Function.Injective c := by
    intro i j hij
    exact Fin.ext (e.injective (Subtype.ext hij))
  have hcV : ∀ i, c i ∈ V := fun i => (e i).property
  obtain ⟨U, hU, hdis⟩ := (finite_range c).t2_separation
  have hs : ∀ i, ∃ s > 0, Metric.closedBall (c i) s ⊆ U (c i) ∩ V := by
    intro i
    apply Metric.nhds_basis_closedBall.mem_iff.mp
    exact ((hU (c i)).2.inter hV).mem_nhds ⟨(hU (c i)).1, hcV i⟩
  choose s hspos hs using hs
  refine ⟨c, s, fun i => ⟨hspos i, (hs i).trans inter_subset_right⟩, ?_⟩
  intro i j hij
  exact (hdis (mem_range_self i) (mem_range_self j) (fun h => hij (hc h))).mono
    (Metric.ball_subset_closedBall.trans ((hs i).trans inter_subset_left))
    (Metric.ball_subset_closedBall.trans ((hs j).trans inter_subset_left))

end CriticalFK.P61.Boundary

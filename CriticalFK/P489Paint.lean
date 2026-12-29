import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-! P489: a function on a compact space which jumps only a little on finitely many closed sets is near a continuous
one, on each of these sets with its own error (partition of unity). -/
noncomputable section
open Set Filter Topology
namespace CriticalFK.P489

theorem paint {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Finite ι] (c : X → ℂ)
    (hc : ∀ x, c x ∈ Metric.closedBall (0 : ℂ) 1) (Z : ι → Set X) (hZ : ∀ i, IsClosed (Z i)) (r : ι → ℝ)
    (h : ∀ i, ∀ x ∈ Z i, ∀ᶠ y in 𝓝 x, y ∈ Z i → dist (c x) (c y) < r i) :
    ∃ G : X → ℂ, Continuous G ∧ (∀ x, G x ∈ Metric.closedBall (0 : ℂ) 1) ∧
      ∀ i, ∀ x ∈ Z i, dist (G x) (c x) < r i := by
  let t : X → Set ℂ := fun x => Metric.closedBall 0 1 ∩ ⋂ i, {z | x ∈ Z i → z ∈ Metric.ball (c x) (r i)}
  have ht : ∀ x, Convex ℝ (t x) := by
    refine fun x => (convex_closedBall _ _).inter (convex_iInter fun i => ?_)
    by_cases hx : x ∈ Z i
    · rw [show {z | x ∈ Z i → z ∈ Metric.ball (c x) (r i)} = Metric.ball (c x) (r i) by ext z; simp [hx]]
      exact convex_ball (c x) (r i)
    · rw [show {z | x ∈ Z i → z ∈ Metric.ball (c x) (r i)} = univ by ext z; simp [hx]]
      exact convex_univ
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const ht fun x => by
    refine ⟨c x, ?_⟩
    have h1 : ∀ i, ∀ᶠ y in 𝓝 x, y ∈ Z i → dist (c x) (c y) < r i := fun i => by
      by_cases hx : x ∈ Z i
      · exact h i x hx
      · filter_upwards [(hZ i).isOpen_compl.mem_nhds hx] with y hy hy'
        exact absurd hy' hy
    filter_upwards [eventually_all.2 h1] with y hy
    exact ⟨hc x, mem_iInter.2 hy⟩
  exact ⟨g, g.continuous, fun x => (hg x).1, fun i x hx => mem_iInter.1 (hg x).2 i hx⟩

/-- The condition of `paint` on the image of a compact set, for a function which is continuous there. -/
theorem paint_cell {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y]
    {c : X → ℂ} {s : Y → X} (hs : Continuous s) (hi : Function.Injective s) (hc : Continuous (c ∘ s)) {r : ℝ} (hr : 0 < r) :
    ∀ x ∈ range s, ∀ᶠ y in 𝓝 x, y ∈ range s → dist (c x) (c y) < r := by
  rintro _ ⟨p, rfl⟩
  have h1 : IsClosed (s '' {q | r ≤ dist (c (s p)) (c (s q))}) :=
    ((isClosed_le continuous_const (continuous_const.dist hc)).isCompact.image hs).isClosed
  have h2 : s p ∉ s '' {q | r ≤ dist (c (s p)) (c (s q))} := by
    rintro ⟨q, hq, h⟩
    rw [hi h] at hq
    simp only [mem_ofPred_eq, dist_self] at hq; linarith
  filter_upwards [h1.isOpen_compl.mem_nhds h2] with y hy
  rintro ⟨q, rfl⟩
  by_contra h3
  exact hy ⟨q, not_lt.1 h3, rfl⟩

end CriticalFK.P489

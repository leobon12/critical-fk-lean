import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Thickening

/-! P472, part 42: a function on a closed set with small sets attached to it is continuous, if it is continuous on each piece and the images of the
small sets are small. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P472

theorem attached_cont {X Y : Type*} [MetricSpace X] [MetricSpace Y] {B : Set X} (hB : IsClosed B) {D : ℕ → Set X} (hD : ∀ n, IsCompact (D n))
    (hj : ∀ n m, n ≠ m → Disjoint (D n) (D m)) (hm : ∀ n, (D n).Nonempty → ∃ r, r ∈ D n ∩ B)
    (hs : ∀ ε > 0, {n | ε ≤ diam (D n)}.Finite) {g : X → Y} (gB : ContinuousOn g B) (gD : ∀ n, ContinuousOn g (D n))
    (gs : ∀ ε > 0, {n | ∃ x ∈ D n, ∃ y ∈ D n, ε ≤ dist (g x) (g y)}.Finite) : ContinuousOn g (B ∪ ⋃ n, D n) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  -- the finitely many pieces which matter near `x`
  have hB1 : ∃ δ > 0, ∀ y ∈ B, dist y x < δ → dist (g y) (g x) < ε / 2 := by
    by_cases hxB : x ∈ B
    · obtain ⟨δ, h1, h2⟩ := Metric.continuousWithinAt_iff.1 (gB x hxB) (ε / 2) (by positivity)
      exact ⟨δ, h1, fun y hy h => h2 hy h⟩
    · obtain ⟨δ, h1, h2⟩ := Metric.isOpen_iff.1 hB.isOpen_compl x hxB
      exact ⟨δ, h1, fun y hy h => absurd hy (h2 h)⟩
  obtain ⟨δ, hδ, h1⟩ := hB1
  have hF : ({n | δ / 2 ≤ diam (D n)} ∪ {n | ∃ x ∈ D n, ∃ y ∈ D n, ε / 2 ≤ dist (g x) (g y)}).Finite :=
    (hs _ (by positivity)).union (gs _ (by positivity))
  have hN : ∀ n, ∃ η > 0, ∀ y ∈ D n, dist y x < η → dist (g y) (g x) < ε := fun n => by
    by_cases hxD : x ∈ D n
    · obtain ⟨η, h2, h3⟩ := Metric.continuousWithinAt_iff.1 (gD n x hxD) ε hε
      exact ⟨η, h2, fun y hy h => h3 hy h⟩
    · obtain ⟨η, h2, h3⟩ := Metric.isOpen_iff.1 (hD n).isClosed.isOpen_compl x hxD
      exact ⟨η, h2, fun y hy h => absurd hy (h3 h)⟩
  choose η hη h2 using hN
  obtain ⟨κ, hκ, h3⟩ : ∃ κ > 0, ∀ n ∈ hF.toFinset, κ ≤ η n := by
    rcases hF.toFinset.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · refine ⟨hF.toFinset.inf' h η, (Finset.lt_inf'_iff h).2 fun n _ => hη n, fun n hn => Finset.inf'_le _ hn⟩
  refine ⟨min (δ / 2) κ, lt_min (by positivity) hκ, fun {y} hy hyx => ?_⟩
  rcases hy with hy | hy
  · exact (h1 y hy (hyx.trans_le ((min_le_left _ _).trans (by linarith)))).trans (by linarith)
  · obtain ⟨n, hy⟩ := mem_iUnion.1 hy
    by_cases hn : n ∈ hF.toFinset
    · exact h2 n y hy (hyx.trans_le ((min_le_right _ _).trans (h3 n hn)))
    · rw [Finite.mem_toFinset] at hn
      have k1 : diam (D n) < δ / 2 := not_le.1 fun h => hn (Or.inl h)
      obtain ⟨r, hr, hrB⟩ := hm n ⟨y, hy⟩
      have k2 : dist (g y) (g r) < ε / 2 := not_le.1 fun h => hn (Or.inr ⟨y, hy, r, hr, h⟩)
      have k3 : dist r y ≤ diam (D n) := dist_le_diam_of_mem (hD n).isBounded hr hy
      have k4 : dist r x < δ := by
        have := dist_triangle r y x
        have := hyx.trans_le (min_le_left (δ / 2) κ)
        linarith
      have := h1 r hrB k4
      have := dist_triangle (g y) (g r) (g x)
      linarith

end CriticalFK.P472

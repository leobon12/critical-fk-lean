import CriticalFK.F01VerticalGluing

/-! Finite rows and rectangular grids of compact chart neighborhoods. -/
noncomputable section
open Set
open IGBlueprint (Sph)

namespace CriticalFK.F01.ComplexAtlas
variable {X : Type*} [TopologicalSpace X] (A : ComplexAtlas X)

theorem join_chart_row (T : X ≃ₜ Sph) (x : ℕ → ℝ) (hx : StrictMono x)
    {c d : ℝ} (hcd : c < d) (n : ℕ)
    (hcell : ∀ i ≤ n, A.HasChartNeighborhood
      (diskParameter T '' closedRect (x i) (x (i + 1)) c d)) :
    A.HasChartNeighborhood (diskParameter T '' closedRect (x 0) (x (n + 1)) c d) := by
  induction n with
  | zero => exact hcell 0 le_rfl
  | succ n ih =>
      apply A.join_rectangle_neighborhoods T (hx (Nat.zero_lt_succ n)) (hx (Nat.lt_succ_self _)) hcd
      · exact ih (fun i hi => hcell i (hi.trans (Nat.le_succ n)))
      · exact hcell (n + 1) le_rfl

theorem join_chart_column (T : X ≃ₜ Sph) (y : ℕ → ℝ) (hy : StrictMono y)
    {a b : ℝ} (hab : a < b) (n : ℕ)
    (hcell : ∀ j ≤ n, A.HasChartNeighborhood
      (diskParameter T '' closedRect a b (y j) (y (j + 1)))) :
    A.HasChartNeighborhood (diskParameter T '' closedRect a b (y 0) (y (n + 1))) := by
  induction n with
  | zero => exact hcell 0 le_rfl
  | succ n ih =>
      apply A.join_rectangle_neighborhoods_vertical T hab (hy (Nat.zero_lt_succ n))
        (hy (Nat.lt_succ_self _))
      · exact ih (fun j hj => hcell j (hj.trans (Nat.le_succ n)))
      · exact hcell (n + 1) le_rfl

theorem join_chart_grid (T : X ≃ₜ Sph) (x y : ℕ → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcell : ∀ i < m, ∀ j < n, A.HasChartNeighborhood
      (diskParameter T '' closedRect (x i) (x (i + 1)) (y j) (y (j + 1)))) :
    A.HasChartNeighborhood (diskParameter T '' closedRect (x 0) (x m) (y 0) (y n)) := by
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ m =>
      cases n with
      | zero => exact (Nat.lt_irrefl 0 hn).elim
      | succ n =>
          apply A.join_chart_column T y hy (hx (Nat.zero_lt_succ m)) n
          intro j hj
          apply A.join_chart_row T x hx (hy (Nat.lt_succ_self j)) m
          intro i hi
          exact hcell i (Nat.lt_succ_of_le hi) j (Nat.lt_succ_of_le hj)

end CriticalFK.F01.ComplexAtlas

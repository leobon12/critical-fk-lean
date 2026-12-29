import CriticalFK.P215LoopArcs
import CriticalFK.P215Hitting
import CriticalFK.P215Compact

/-! The deterministic local-connection induction for graph balls of a null
family of simple loops. New loops attach to the preceding graph ball. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10 IGBlueprint.Lib

theorem loop_distance_le_diameter {L : ST3.Loop} {x y : Sph}
    (hx : x ∈ L.trace) (hy : y ∈ L.trace) : sdist x y ≤ L.diameter :=
  Metric.dist_le_diam_of_mem (loop_trace_compact L).isBounded hx hy

theorem one_loop_near {G : WallGraph} {j : ℕ} {L : ST3.Loop}
    (hv : G.vertex L) (hd : graphDistance G L ≤ j) (hs : L.IsSimple)
    {N : Region} (hN : IsOpen N) {x : Sph} (hxN : x ∈ N) :
    ∃ δ > 0, ∀ y ∈ L.trace, sdist x y < δ → WallJoin G j N x y := by
  by_cases hx : x ∈ L.trace
  · obtain ⟨r, hr, hball⟩ := (ST3.spherical_open_iff N).mp hN x hxN
    obtain ⟨δ, hδ, hconn⟩ := loop_short_connections hv hd hs hx hr
    refine ⟨δ, hδ, fun y hy hxy => ?_⟩
    obtain ⟨a, ha, has, haf, hat⟩ := hconn y hy hxy
    refine ⟨a, ha, has, haf, fun z hz => hball z ?_⟩
    exact (sdist_le_diameter (has ▸ curve_start_mem a) hz).trans_lt hat
  · obtain ⟨δ, hδ, hball⟩ := (ST3.spherical_open_iff L.traceᶜ).mp
      (loop_trace_compact L).isClosed.isOpen_compl x hx
    exact ⟨δ, hδ, fun y hy hxy => False.elim (hball y hxy hy)⟩

theorem finite_loops_near {G : WallGraph} {j : ℕ} {F : Set ST3.Loop}
    (hF : F.Finite) (hloops : ∀ L ∈ F,
      G.vertex L ∧ graphDistance G L ≤ j ∧ L.IsSimple)
    {N : Region} (hN : IsOpen N) {x : Sph} (hxN : x ∈ N) :
    ∃ δ > 0, ∀ L ∈ F, ∀ y ∈ L.trace, sdist x y < δ → WallJoin G j N x y := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert L F hLF hF ih =>
    have hL := hloops L (mem_insert L F)
    obtain ⟨δ₁, hδ₁, h₁⟩ := one_loop_near hL.1 hL.2.1 hL.2.2 hN hxN
    obtain ⟨δ₂, hδ₂, h₂⟩ := ih (fun M hM => hloops M (mem_insert_of_mem L hM))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    intro M hM y hy hxy
    rcases hM with rfl | hM
    · exact h₁ y hy (hxy.trans_le (min_le_left _ _))
    · exact h₂ M hM y hy (hxy.trans_le (min_le_right _ _))

/-- The near-point assertion is vacuous outside a closed preceding ball. -/
theorem preceding_ball_near {G : WallGraph} {j : ℕ}
    (hc : IsClosed (graphBall G j)) (h : ShortConnections G j)
    {N : Region} (hN : IsOpen N) {x : Sph} (hxN : x ∈ N) :
    ∃ δ > 0, ∀ y ∈ graphBall G j, sdist x y < δ → WallJoin G j N x y := by
  by_cases hx : x ∈ graphBall G j
  · exact shortConnections_within h hN hx hxN
  · obtain ⟨δ, hδ, hball⟩ := (ST3.spherical_open_iff (graphBall G j)ᶜ).mp
      hc.isOpen_compl x hx
    exact ⟨δ, hδ, fun y hy hxy => False.elim (hball y hxy hy)⟩

theorem graphBall_successor_near {G : WallGraph} {j : ℕ}
    (hc : IsClosed (graphBall G j)) (h : ShortConnections G j)
    (hs : ∀ L, G.vertex L → L.IsSimple)
    (hn : ∀ r > 0, {L | G.vertex L ∧ r ≤ L.diameter}.Finite)
    {N : Region} (hN : IsOpen N) {x : Sph} (hxN : x ∈ N) :
    ∃ δ > 0, ∀ y ∈ graphBall G (j + 1), sdist x y < δ →
      WallJoin G (j + 1) N x y := by
  obtain ⟨d, hd, hpre⟩ := preceding_ball_near hc h hN hxN
  obtain ⟨e, he, hNball⟩ := (ST3.spherical_open_iff N).mp hN x hxN
  let r := min d e / 3
  have hr : 0 < r := div_pos (lt_min hd he) (by norm_num)
  have hrd : 2 * r < d := by dsimp [r]; linarith [min_le_left d e]
  have hre : 2 * r < e := by dsimp [r]; linarith [min_le_right d e]
  let F := {L | G.vertex L ∧ graphDistance G L ≤ (j + 1 : ℕ) ∧ r ≤ L.diameter}
  have hF : F.Finite := (hn r hr).subset (fun _ hL => ⟨hL.1, hL.2.2⟩)
  obtain ⟨δ₀, hδ₀, hlarge⟩ := finite_loops_near hF
    (fun L hL => ⟨hL.1, hL.2.1, hs L hL.1⟩) hN hxN
  refine ⟨min r δ₀, lt_min hr hδ₀, fun y hy hxy => ?_⟩
  obtain ⟨L, hv, hdist, hyL⟩ := (mem_graphBall_iff G (j + 1) y).mp hy
  by_cases hsize : r ≤ L.diameter
  · exact hlarge L ⟨hv, hdist, hsize⟩ y hyL (hxy.trans_le (min_le_right _ _))
  · have hsmall : L.diameter < r := lt_of_not_ge hsize
    have hxy' : sdist x y < r := hxy.trans_le (min_le_left _ _)
    have hnear : ∀ z ∈ L.trace, sdist x z < 2 * r := by
      intro z hz
      have htri := CurveBorel.sdist_triangle x y z
      have hdiam := loop_distance_le_diameter hyL hz
      linarith
    obtain ⟨z, hzL, hzpre⟩ := reached_loop_attachment hdist
    have hxz := wallJoin_mono (Nat.le_succ j) Subset.rfl
      (hpre z hzpre ((hnear z hzL).trans hrd))
    have hzy := wallJoin_mono (le_refl (j + 1))
      (fun u hu => hNball u ((hnear u hu).trans hre))
      (loop_wallJoin hv hdist (hs L hv) hzL hyL)
    exact wallJoin_trans hxz hzy

theorem shortConnections_succ {G : WallGraph} {j : ℕ}
    (hc : IsClosed (graphBall G j)) (h : ShortConnections G j)
    (hs : ∀ L, G.vertex L → L.IsSimple)
    (hn : ∀ r > 0, {L | G.vertex L ∧ r ≤ L.diameter}.Finite) :
    ShortConnections G (j + 1) := by
  intro x _ ε hε
  obtain ⟨δ, hδ, hconn⟩ := graphBall_successor_near hc h hs hn
    (Metric.isOpen_ball (x := x) (ε := ε / 3)) (Metric.mem_ball_self (by positivity))
  refine ⟨δ, hδ, fun y hy hxy => ?_⟩
  obtain ⟨a, ha, has, haf, hat⟩ := hconn y hy hxy
  exact ⟨a, ha, has, haf, curve_diameter_lt_of_ball hε hat⟩

/-- Deterministic local-connection theorem used after the geometric graph
ball identification. -/
theorem shortConnections_of_simple_null_family {G : WallGraph}
    (hc : ∀ j, IsClosed (graphBall G j))
    (hs : ∀ L, G.vertex L → L.IsSimple)
    (hn : ∀ r > 0, {L | G.vertex L ∧ r ≤ L.diameter}.Finite) :
    ∀ j, ShortConnections G j := by
  intro j
  induction j with
  | zero => exact shortConnections_zero_of_simple G (hs _ (Or.inl rfl))
  | succ j ih => exact shortConnections_succ (hc j) ih hs hn

/-- Compactness and short connections can be proved together, without
assuming the sweep identification. The same near-point construction shows
that the complement of the next ball is open. -/
theorem compact_short_of_simple_null_family {G : WallGraph}
    (hs : ∀ L, G.vertex L → L.IsSimple)
    (hn : ∀ r > 0, {L | G.vertex L ∧ r ≤ L.diameter}.Finite) :
    ∀ j, IsCompact (graphBall G j) ∧ ShortConnections G j := by
  intro j
  induction j with
  | zero =>
    exact ⟨by rw [graphBall_zero]; exact loop_trace_compact _,
      shortConnections_zero_of_simple G (hs _ (Or.inl rfl))⟩
  | succ j ih =>
    have hclosed : IsClosed (graphBall G (j + 1)) := by
      rw [← isOpen_compl_iff, ST3.spherical_open_iff]
      intro x hx
      obtain ⟨δ, hδ, hconn⟩ := graphBall_successor_near ih.1.isClosed ih.2 hs hn
        isOpen_univ (mem_univ x)
      refine ⟨δ, hδ, fun y hy hyball => ?_⟩
      obtain ⟨a, ha, has, _, _⟩ := hconn y hyball hy
      exact hx (has ▸ finiteWallArcs_trace ha (curve_start_mem a))
    exact ⟨hclosed.isCompact, shortConnections_succ ih.1.isClosed ih.2 hs hn⟩

end CriticalFK.P215

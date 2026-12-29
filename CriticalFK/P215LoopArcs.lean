import CriticalFK.P215Arcs
import MoT.Pf.S01_M6
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Actual subarcs of a simple physical loop, including the zeroth graph
ball. The topological arc is converted to the directed curve quotient. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10 IGBlueprint.Lib MoT.Top.Moore

theorem loop_isSCC {L : ST3.Loop} (hL : L.IsSimple) : IsSCC L.trace := by
  obtain ⟨η, rfl, hi⟩ := hL
  rw [ST3.trace_loopOf]
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  refine ⟨η ∘ e.symm, η.continuous.comp e.symm.continuous,
    hi.comp e.symm.injective, ?_⟩
  rw [range_comp, e.symm.surjective.range_eq, image_univ]

theorem isArc_curve {A : Region} {x y : Sph} (h : IsArc A x y) :
    ∃ a : Curve, a.Simple ∧ a.start = x ∧ a.finish = y ∧ a.trace = A := by
  obtain ⟨γ, hc, hi, h0, h1, hA⟩ := h
  let p : RawCurve := ⟨γ, hc⟩
  exact ⟨Curve.ofRaw p, N4_5B.simple_ofRaw hi,
    (N4_3Rep.start_ofRaw p).trans h0, (N4_3Rep.finish_ofRaw p).trans h1,
    (N19_2.trace_ofRaw p).trans hA⟩

theorem loop_wallJoin {G : WallGraph} {j : ℕ} {L : ST3.Loop}
    (hv : G.vertex L) (hd : graphDistance G L ≤ j) (hs : L.IsSimple)
    {x y : Sph} (hx : x ∈ L.trace) (hy : y ∈ L.trace) :
    WallJoin G j L.trace x y := by
  by_cases he : x = y
  · subst y
    exact wallJoin_refl ((mem_graphBall_iff _ _ _).mpr ⟨L, hv, hd, hx⟩) hx
  · obtain ⟨A, B, hA, _, hAB, _⟩ :=
      MoT.Pf.S01_M4.exists_two_arcs (loop_isSCC hs) hx hy he
    obtain ⟨a, ha, hax, hay, hat⟩ := isArc_curve hA
    have hat' : a.trace ⊆ L.trace := by rw [hat, ← hAB]; exact subset_union_left
    exact ⟨a, .arc a L hv hd ha hat', hax, hay, hat'⟩

theorem diameter_le_of_pairwise {A : Region} (hA : A.Nonempty) {r : ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ A, sdist x y ≤ r) : sDiam A ≤ r := by
  obtain ⟨x, hx⟩ := hA
  apply csSup_le (show {d | ∃ x ∈ A, ∃ y ∈ A, d = sdist x y}.Nonempty from
    ⟨sdist x x, x, hx, x, hx, rfl⟩)
  rintro d ⟨u, hu, v, hv, rfl⟩
  exact h u hu v hv

theorem curve_diameter_lt_of_ball {a : Curve} {x : Sph} {ε : ℝ} (hε : 0 < ε)
    (h : a.trace ⊆ Metric.ball x (ε / 3)) : sDiam a.trace < ε := by
  apply lt_of_le_of_lt (diameter_le_of_pairwise ⟨a.start, curve_start_mem a⟩ ?_)
    (show 2 * (ε / 3) < ε by linarith)
  intro u hu v hv
  have hu' : dist u x < ε / 3 := h hu
  have hv' : dist v x < ε / 3 := h hv
  change dist u v ≤ 2 * (ε / 3)
  have ht := dist_triangle u x v
  rw [dist_comm x v] at ht
  linarith

theorem loop_short_connections {G : WallGraph} {j : ℕ} {L : ST3.Loop}
    (hv : G.vertex L) (hd : graphDistance G L ≤ j) (hs : L.IsSimple)
    {x : Sph} (hx : x ∈ L.trace) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ L.trace, sdist x y < δ → ∃ a : Curve,
      FiniteWallArcs G j a ∧ a.start = x ∧ a.finish = y ∧ sDiam a.trace < ε := by
  obtain ⟨N, hN, hconn⟩ := MoT.Pf.S01_M6.exists_short_arc (loop_isSCC hs) hx
    (Metric.isOpen_ball (x := x) (ε := ε / 3)) (Metric.mem_ball_self (by positivity))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨δ, hδ, fun y hy hxy => ?_⟩
  have hyN : y ∈ N := hball (by
    change sdist y x < δ
    simpa only [CurveBorel.sdist_comm] using hxy)
  rcases hconn y ⟨hyN, hy⟩ with he | ⟨A, hA, hAL⟩
  · subst y
    refine ⟨Curve.const x, .point x ((mem_graphBall_iff _ _ _).mpr ⟨L, hv, hd, hx⟩),
      DefectA06.start_const x, const_finish x, ?_⟩
    apply curve_diameter_lt_of_ball hε
    rw [DefectA06.trace_const, singleton_subset_iff]
    exact Metric.mem_ball_self (by positivity)
  · obtain ⟨a, ha, hax, hay, hat⟩ :=
      isArc_curve (MoT.Pf.S01_M4.isArc_symm hA)
    have ht : a.trace ⊆ L.trace ∩ Metric.ball x (ε / 3) := hat ▸ hAL
    exact ⟨a, .arc a L hv hd ha (ht.trans inter_subset_left), hax, hay,
      curve_diameter_lt_of_ball hε (ht.trans inter_subset_right)⟩

theorem shortConnections_zero_of_simple (G : WallGraph) (hs : G.base.loop.IsSimple) :
    ShortConnections G 0 := by
  intro x hx ε hε
  rw [graphBall_zero] at hx
  obtain ⟨δ, hδ, hconn⟩ := loop_short_connections (G := G) (j := 0) (Or.inl rfl)
    (by simp [graphDistance_base]) hs hx hε
  exact ⟨δ, hδ, fun y hy hxy => hconn y (graphBall_zero G ▸ hy) hxy⟩

end CriticalFK.P215

import CriticalFK.P215SweepHoles
import CriticalFK.P215Regularity

/-! Shrinking complementary holes exclude an unreachable nonconstant wall. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10

theorem distance_le_of_touch {G : WallGraph} {L : ST3.Loop} {j : ℕ}
    (hv : G.vertex L) (ht : (L.trace ∩ graphBall G j).Nonempty) :
    graphDistance G L ≤ (j + 1 : ℕ) := by
  obtain ⟨x, hxL, hx⟩ := ht
  obtain ⟨M, hM, hd, hxM⟩ := (mem_graphBall_iff G j x).mp hx
  by_cases he : L = M
  · subst M
    exact hd.trans (by exact_mod_cast Nat.le_succ j)
  · obtain ⟨n, hn, hw⟩ := (graphDistance_le_iff G M j).mp hd
    have ha : G.adjacent M L := ⟨hM, hv, Ne.symm he, x, hxM, hxL⟩
    exact (graphDistance_le_of_walk (walk_append hw (.cons ha (.nil L hv)))).trans
      (by exact_mod_cast Nat.add_le_add_right hn 1)

theorem loop_preconnected (L : ST3.Loop) : IsPreconnected L.trace :=
  (isConnected_range (Quot.out L : ST3.ParametrizedLoop).continuous).isPreconnected

theorem simple_trace_nontrivial {L : ST3.Loop} (hL : L.IsSimple) : L.trace.Nontrivial :=
  P209.simple_trace_nontrivial hL

theorem reachable_of_small_holes {G : WallGraph} {L : ST3.Loop}
    (hv : G.vertex L) (hs : L.IsSimple) (hL : L.trace ⊆ G.gasket)
    (hh : ∀ r > 0, ∃ j : ℕ, ∀ x ∈ G.gasket, x ∉ graphBall G j →
      ∃ V : Region, IsOpen V ∧ x ∈ V ∧ frontier V ⊆ graphBall G j ∧
        sDiam (closure V) ≤ r) : graphDistance G L < ⊤ := by
  by_contra hn
  have htop : graphDistance G L = ⊤ := not_lt_top_iff.mp hn
  have hoff : ∀ j, Disjoint L.trace (graphBall G j) := by
    intro j
    refine disjoint_left.2 fun x hx hxj => ?_
    have hd := distance_le_of_touch hv ⟨x, hx, hxj⟩
    rw [htop] at hd
    exact (not_le_of_gt (ENat.natCast_lt_top (j + 1))) hd
  obtain ⟨x, hx, y, hy, hxy⟩ := simple_trace_nontrivial hs
  have hr : 0 < sdist x y := dist_pos.mpr hxy
  obtain ⟨j, hj⟩ := hh (sdist x y / 2) (half_pos hr)
  obtain ⟨V, ho, hxV, hf, hd⟩ := hj x (hL hx) (fun h => disjoint_left.mp (hoff j) hx h)
  have hsub : L.trace ⊆ V := MoT.Pf.S01_M4.subset_of_disjoint_frontier ho
    (loop_preconnected L) ((hoff j).mono_right hf) ⟨x, hx, hxV⟩
  have hle := (sdist_le_diameter (subset_closure (hsub hx))
    (subset_closure (hsub hy))).trans hd
  linarith

end CriticalFK.P215

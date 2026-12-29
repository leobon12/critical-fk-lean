import CriticalFK.P1021Deletion
import CriticalFK.P1021Marks
import CriticalFK.P208Circle

/-! Self comparison is automatic for a valid system with actual levels.
Thus the deletion audit needs no extra comparison assumption. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1021
open S10 P801

theorem noProperBoundaryComponent_self {p : Bool} {S : WallSystem}
    (hS : ValidSystem p S) {W V : S10.Wall} (hW : Occurs S W) (hV : Occurs S V)
    (s t : Side) : ¬ ProperBoundaryComponent (W.side s) (V.side t) := by
  rintro ⟨f, hf, hi, I, _, _, hI, _, hinside, hend, _, _⟩
  have hb (θ : ℝ) : f (cis θ) ∈ V.loop.trace := by
    rw [← (P209.sides (hS.1 V hV).1 t).frontierA,
      ← P208.extended_frontier hf hi]
    exact ⟨_, P208.cpt_frontier θ, rfl⟩
  by_cases he : W.loop = V.loop
  · obtain ⟨θ, hθ⟩ := hI
    exact (P209.sides (hS.1 W hW).1 s).disjA.le_bot
      ⟨hinside θ hθ, he ▸ hb θ⟩
  · rw [(P209.sides (hS.1 W hW).1 s).frontierA] at hend
    exact (hS.2.2.2 W V hW hV he).le_bot ⟨hend, hb (sInf I)⟩

theorem rootedComparison_self {p : Bool} {S : WallSystem} {h : PlaneField}
    (hS : ValidSystem p S)
    (hh : ∀ W, Occurs S W → IsActualLevel h W (actualLevel h W))
    (a : ST3.Sphere) : RootedComparison a a h h S S 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro W V s t hW hV _ _ hsub hne
    have hl : W.loop ≠ V.loop := by
      intro he
      obtain ⟨n, hn⟩ := hW
      obtain ⟨m, hm⟩ := hV
      have hnm := hS.2.1 n m W V hn hm he
      subst m
      have hwv : W = V := Option.some.inj (hn.symm.trans hm)
      subst V
      rcases P209.side_cases s t with hst | hst
      · subst t
        simp only [sub_zero, sub_self, abs_zero] at hne
        linarith [heightGap_pos]
      · obtain ⟨x, hx⟩ := (P209.sides (hS.1 W ⟨n, hn⟩).1 s).connA.nonempty
        exact (P209.sides (hS.1 W ⟨n, hn⟩).1 s).disj.le_bot
          ⟨hx, hst ▸ hsub hx⟩
    obtain ⟨X, u, hX, hchild, hWX⟩ :=
      P209.exists_child hS hV (show P209.Inn S V t W s from ⟨hW, hl, hsub⟩)
    exact ⟨X, u, hchild, hWX, hX.2.2⟩
  · intro W V s t hW hV _ _ _
    exact noProperBoundaryComponent_self hS hW hV s t
  · intro W V s t hW hV _ _ he
    have hc : sideChart W s = sideChart V t := by simp only [sideChart, he]
    have hw := (hh W hW).2 s
    rw [hc] at hw
    simpa only [sub_zero, realSideMean] using P205.trace_unique hw ((hh V hV).2 t)

/-- Any intended nonempty spherical sample with small cells contradicts
the old Gap6: choose a point on one wall and remove that wall. This does
not assert existence of such a sample; all sample data remain explicit. -/
theorem Gap6_false_of_spherical_sample {p : Bool} {S : WallSystem} {h : PlaneField}
    (hS : ValidSystem p S) (hs : SphericalHierarchy h S)
    (hm : SmallCommonCells univ S S) {W : S10.Wall} (hW : Occurs S W) :
    ¬ UnexhaustedRerootingTopology := by
  obtain ⟨a, ha⟩ := (P209.simple_trace_nontrivial (hS.1 W hW).1.1).nonempty
  exact Gap6_false_of_wall_root hS (P801.rooted_of_spherical hs a)
    (rootedComparison_self hS hs.1 a) hm hW ha

end CriticalFK.P1021

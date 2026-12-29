import CriticalFK.P801Plan
import CriticalFK.P209Enc

/-! Deleting a wall through the root is invisible to the rooted hypotheses.
This audits the former interface without root exhaustion. P801.Gap6 now
includes exhaustion and is not the conclusion of the refutation below. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1021
open S10 P801

def eraseLoop (S : WallSystem) (W : S10.Wall) : WallSystem :=
  fun n => (S n).filter fun V => decide (V.loop ≠ W.loop)

theorem eraseLoop_eq_some {S : WallSystem} {W V : S10.Wall} {n : ℕ} :
    eraseLoop S W n = some V ↔ S n = some V ∧ V.loop ≠ W.loop := by
  simp only [eraseLoop, Option.filter_eq_some_iff, decide_eq_true_eq]

theorem occurs_eraseLoop {S : WallSystem} {W V : S10.Wall} :
    Occurs (eraseLoop S W) V ↔ Occurs S V ∧ V.loop ≠ W.loop := by
  simp only [Occurs, eraseLoop_eq_some, exists_and_right]

theorem valid_eraseLoop {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    (W : S10.Wall) : ValidSystem p (eraseLoop S W) := by
  refine ⟨fun V hV => hS.1 V (occurs_eraseLoop.mp hV).1, ?_, ?_, ?_⟩
  · intro n m V X hn hm he
    exact hS.2.1 n m V X (eraseLoop_eq_some.mp hn).1
      (eraseLoop_eq_some.mp hm).1 he
  · intro ε hε
    apply (hS.2.2.1 ε hε).subset
    rintro n ⟨V, hn, hv⟩
    exact ⟨V, (eraseLoop_eq_some.mp hn).1, hv⟩
  · intro V X hV hX he
    exact hS.2.2.2 V X (occurs_eraseLoop.mp hV).1 (occurs_eraseLoop.mp hX).1 he

theorem not_sameSystem_eraseLoop {S : WallSystem} {W : S10.Wall}
    (hW : Occurs S W) : ¬ SameSystem S (eraseLoop S W) := by
  intro he
  obtain ⟨V, hV, hv⟩ := he.1 W hW
  exact (occurs_eraseLoop.mp hV).2 hv.1.symm

theorem sideTree_eraseLoop {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {a : ST3.Sphere} {h : PlaneField} {W V : S10.Wall} {s : Side}
    {D : JordanHierarchy} (ha : a ∈ W.loop.trace) (hav : a ∉ V.side s)
    (hD : SideTree h S V s D) : SideTree h (eraseLoop S W) V s D := by
  refine ⟨hD.1, hD.2.1, ?_, ?_⟩
  · intro q hq haq
    obtain ⟨X, t, hX, he, hh⟩ := hD.2.2.1 q hq haq
    refine ⟨X, t, occurs_eraseLoop.mpr ⟨hX, ?_⟩, he, hh⟩
    intro hew
    have hac : a ∈ closure (D.tree.domain q) := by
      rw [← he]
      exact (P209.sides (hS.1 X hX).1 t).clA (hew.symm ▸ ha)
    have hc : closure (D.tree.domain q) ⊆ D.tree.domain [] := by
      simpa only [List.append_nil] using
        D.tree.closure_proper_suffix hq [] (by simpa using haq)
    exact hav (hD.1 ▸ hc hac)
  · intro X hX hx
    exact hD.2.2.2 X (occurs_eraseLoop.mp hX).1 hx

theorem rootedHierarchy_eraseLoop {p : Bool} {S : WallSystem}
    (hS : ValidSystem p S) {a : ST3.Sphere} {h : PlaneField} {W : S10.Wall}
    (ha : a ∈ W.loop.trace) (hs : RootedSphereHierarchy a h S) :
    RootedSphereHierarchy a h (eraseLoop S W) := by
  refine ⟨fun V hV => hs.1 V (occurs_eraseLoop.mp hV).1, ?_⟩
  intro V hV s hav
  obtain ⟨D, hD, hm, hi⟩ := hs.2 V (occurs_eraseLoop.mp hV).1 s hav
  exact ⟨D, sideTree_eraseLoop hS ha hav hD, hm, hi⟩

theorem directChild_eraseLoop {S : WallSystem} {W V X : S10.Wall} {s : Side}
    (hc : DirectChild S V s X) (hne : X.loop ≠ W.loop) :
    DirectChild (eraseLoop S W) V s X := by
  refine ⟨occurs_eraseLoop.mpr ⟨hc.1, hne⟩, hc.2.1, ?_⟩
  rintro ⟨Y, hY, hYX, hYV, t, hXY, ht⟩
  exact hc.2.2 ⟨Y, (occurs_eraseLoop.mp hY).1, hYX, hYV, t, hXY, ht⟩

theorem rootedComparison_eraseLoop_right {a : ST3.Sphere} {h : PlaneField}
    {S : WallSystem} {W : S10.Wall} (ha : a ∈ W.loop.trace)
    (hc : RootedComparison a a h h S S 0) :
    RootedComparison a a h h S (eraseLoop S W) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro X V s t hX hV hax hav hsub hne
    obtain ⟨Y, u, hY, hXY, hYV⟩ :=
      hc.1 X V s t hX (occurs_eraseLoop.mp hV).1 hax hav hsub hne
    refine ⟨Y, u, directChild_eraseLoop hY ?_, hXY, hYV⟩
    intro he
    exact hav (hY.2.1 (he.symm ▸ ha))
  · intro X V s t hX hV
    exact hc.2.1 X V s t hX (occurs_eraseLoop.mp hV).1
  · intro X V s t hX hV
    exact hc.2.2 X V s t hX (occurs_eraseLoop.mp hV).1

theorem rootedComparison_eraseLoop_left {a : ST3.Sphere} {h : PlaneField}
    {S : WallSystem} (W : S10.Wall) (hc : RootedComparison a a h h S S 0) :
    RootedComparison a a h h (eraseLoop S W) S 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro X V s t hX hV
    exact hc.1 X V s t (occurs_eraseLoop.mp hX).1 hV
  · intro X V s t hX hV
    exact hc.2.1 X V s t (occurs_eraseLoop.mp hX).1 hV
  · intro X V s t hX hV
    exact hc.2.2 X V s t (occurs_eraseLoop.mp hX).1 hV

theorem loop_diameter_le_of_side_ball {V : S10.Wall} (hV : V.Valid)
    {s : Side} {z : ST3.Sphere} {r : ℝ} (hr : 0 ≤ r)
    (hv : V.side s ⊆ Metric.ball z r) : V.loop.diameter ≤ 2 * r := by
  have hsub : V.loop.trace ⊆ Metric.closedBall z r :=
    (P209.sides hV s).clA.trans
      (closure_minimal (hv.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall)
  exact (Metric.diam_mono hsub Metric.isBounded_closedBall).trans (Metric.diam_closedBall hr)

theorem smallCommonCells_eraseLoop_right {p : Bool} {S : WallSystem}
    (hS : ValidSystem p S) {W : S10.Wall} (hW : Occurs S W)
    (hm : SmallCommonCells univ S S) : SmallCommonCells univ S (eraseLoop S W) := by
  have hpos : 0 < W.loop.diameter := Metric.diam_pos
    (P209.simple_trace_nontrivial (hS.1 W hW).1.1)
    (P39.traceCompact W.loop).isCompact.isBounded
  obtain ⟨Z, hZ, hd, hc⟩ := hm
  refine ⟨Z, hZ, hd, ?_⟩
  intro z hz ε hε
  let r := min ε (W.loop.diameter / 4)
  have hr : 0 < r := lt_min hε (by positivity)
  obtain ⟨V, X, s, t, hV, hX, he, hzV, hsub⟩ := hc z hz r hr
  have hXball : X.side t ⊆ Metric.ball z r := by
    rw [← he]
    exact hsub.trans inter_subset_left
  have hne : X.loop ≠ W.loop := by
    intro hl
    have hb := loop_diameter_le_of_side_ball (hS.1 X hX).1 hr.le hXball
    rw [hl] at hb
    have hrW : r ≤ W.loop.diameter / 4 := min_le_right _ _
    linarith
  refine ⟨V, X, s, t, hV, occurs_eraseLoop.mpr ⟨hX, hne⟩, he, hzV, ?_⟩
  exact hsub.trans (inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_left _ _)))

/-- Historical interface, before P801 added root exhaustion. The deletion
counterexample below is deliberately about this old statement only. -/
def UnexhaustedRerootingTopology : Prop :=
  ∀ (p : Bool) (a b : ST3.Sphere) (h k : PlaneField) (S T : WallSystem) (j : ℤ),
    ValidSystem p S → ValidSystem p T →
    RootedSphereHierarchy a h S → RootedSphereHierarchy b k T →
    RootedComparison a b h k S T ((j : ℝ) * commonPeriod) →
    RootedComparison b a k h T S (-((j : ℝ) * commonPeriod)) →
    SmallCommonCells univ S T → SameSystem S T

/-- The old Gap6 excludes a root on every wall even though none of its
premises imposes this exclusion. Deletion preserves ALL its tested data.
This is a conditional counterexample construction, with the starting
sample assumptions displayed rather than postulated as axioms. -/
theorem Gap6_false_of_wall_root {p : Bool} {S : WallSystem}
    {a : ST3.Sphere} {h : PlaneField} {W : S10.Wall}
    (hS : ValidSystem p S) (hs : RootedSphereHierarchy a h S)
    (hc : RootedComparison a a h h S S 0) (hm : SmallCommonCells univ S S)
    (hW : Occurs S W) (ha : a ∈ W.loop.trace) : ¬ UnexhaustedRerootingTopology := by
  intro hgap
  apply not_sameSystem_eraseLoop hW
  apply hgap p a a h h S (eraseLoop S W) 0 hS (valid_eraseLoop hS W) hs
    (rootedHierarchy_eraseLoop hS ha hs)
  · simpa only [Int.cast_zero, zero_mul] using rootedComparison_eraseLoop_right ha hc
  · simpa only [Int.cast_zero, zero_mul, neg_zero] using rootedComparison_eraseLoop_left W hc
  · exact smallCommonCells_eraseLoop_right hS hW hm

end CriticalFK.P1021

import CriticalFK.P221AtlasWindows
import CriticalFK.P221AtlasPatterns

/-! A joint depth interval for every used chart and every crossing caller.
The interval is chosen from the finite atlas before the caller is chosen. -/
noncomputable section
open Set Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem atlas_used_depth_bounds {d : DepthReader} (hd : IsGraphDepth d)
    {J : ExtensionArray} {roots : ℕ → ℕ} {K : Set ℂ} {U : Window}
    (A : HistoryAtlas d J roots K U)
    (hJ : ∀ s, WallNullFamily (comparisonWalls (J s)))
    (hm : ∀ s, GraphLocalMesh d (J s))
    (hr : ∀ s, (comparisonWalls (J s) (roots s)).isSome) :
    ∃ lower upper : ℤ, ∀ s C,
      (∃ x, x ∈ points C.node.domain ∧ points C.node.domain =
        connectedComponentIn (callerGraphLevel (comparisonWalls (J s)) (roots s) C 0) x) →
      (∀ k : Fin 2, stageTrace C k = frontier (points C.node.domain) ∪
        (points C.node.domain \ callerGraphLevel (comparisonWalls (J s)) (roots s) C
          ⟨k.val + 1, by omega⟩)) →
      ¬ closure (points C.node.domain) ⊆ points U → ∀ i : A.Index,
      UsesChart C (points (A.patch 3 i)) →
      lower ≤ (C.depth : ℤ) - A.origin i.val s ∧
        (C.depth : ℤ) - A.origin i.val s ≤ upper := by
  have hbounds (i : A.Index) := used_chart_depth_bounds hd J roots (A.origin i.val)
    hJ hm hr i.val.val (3 * A.radius i.val) (4 * A.radius i.val)
    (by nlinarith [A.positive i.val]) (points U)
    (ball_subset_closedBall.trans (A.contained i.val)) (A.history i.val)
  choose lo hi hb using hbounds
  obtain ⟨lower, hlower⟩ := (Set.finite_range lo).bddBelow
  obtain ⟨upper, hupper⟩ := (Set.finite_range hi).bddAbove
  refine ⟨lower, upper, ?_⟩
  intro s C hD hT hcross i huse
  have hh := hb i s C hD hT
    (huse.1.mono (inter_subset_inter_right _ ball_subset_closedBall))
    (huse.2.mono (inter_subset_inter_right _ ball_subset_closedBall)) hcross
  exact ⟨(hlower (mem_range_self i)).trans hh.1,
    hh.2.trans (hupper (mem_range_self i))⟩

theorem atlas_finite_used_levels {d : DepthReader} (hd : IsGraphDepth d)
    {J : ExtensionArray} {roots : ℕ → ℕ} {K : Set ℂ} {U : Window}
    (A : HistoryAtlas d J roots K U) {T : Type*}
    (C : T → UnroutedCaller) (copy : T → ℕ) (lower upper : ℤ)
    (hb : ∀ t (i : A.Index), UsesChart (C t) (points (A.patch 3 i)) →
      lower ≤ ((C t).depth : ℤ) - A.origin i.val (copy t) ∧
      ((C t).depth : ℤ) - A.origin i.val (copy t) ≤ upper) :
    ∀ i : A.Index, (range (fun t : {t // UsesChart (C t) (points (A.patch 3 i))} =>
      fun k => callerGraphLevel (comparisonWalls (J (copy t.val)))
        (roots (copy t.val)) (C t.val) k ∩ points (A.patch 3 i))).Finite := by
  intro i
  apply finite_used_graphLevels_of_bounds hd J roots (A.origin i.val) C copy
    (points (A.patch 3 i)) lower upper
  · exact finite_histories_restrict _ (A.patch_mono (by norm_num) i) (A.history i.val)
  · exact fun t => hb t i

end CriticalFK.P221

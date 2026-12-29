import CriticalFK.S44StatementsTexts
import CriticalFK.P112Parent

/-! Deterministic checks for the diagonal case of target compatibility. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

theorem compatibleBranches_self (b : CriticalBranch) : CompatibleBranches b b := by
  intro _ _ H _ _
  exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ ch hch =>
    ⟨ch, hch, rfl, rfl, fun _ _ => rfl⟩⟩

/-- A tame trace starting on the source circle never separates its own target. -/
theorem unseparated_target {d : S05.MarkedD} {g : S05.Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < (branchPath (cutReadout 2 (d, g))).1) :
    Unseparated (cutReadout 2 (d, g)) d.2 t := by
  let s := S05.completeAt 2 d g t
  have hT := P112.target_spec hd hg s
  have hη : ‖P103.pathTo d hg s 0‖ = 1 := by
    change ‖S05.parentTrace d g ((0 : ℝ≥0) * s)‖ = 1
    simpa only [zero_mul] using P112.trace_zero hd hg h0
  have hC := P112.comp_chart (P103.pathTo d hg s) hη
    (by simpa only [P103.range_pathTo, S05.complementAt] using hT.1)
  refine ⟨S05.stateAt 2 d g s, ?_, ?_⟩
  · change (if (t : ℝ≥0∞) < S05.duration 2 d g then
      some (S05.stateAt 2 d g (S05.completeAt 2 d g t)) else none) = _
    exact ite_eq_left ht
  · change ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ioo (max 0 (1 - ε)) 1,
      (r : ℂ) * d.2 ∈ S05.componentChart (S05.targetComponent d g s) '' IGBlueprint.D
    change ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ioo (max 0 (1 - ε)) 1,
      (r : ℂ) * d.2 ∈ S05.componentChart (S05.targetComponent d g s) '' Metric.ball 0 1
    rw [hC.bij.image_eq]
    exact hT.2

/-- At each matched child time the parent is still alive, so the own-target
separation premise in `NoCommonChildAfter` cannot hold. -/
theorem noCommonChildAfter_self {d : S05.MarkedD} {g : S05.Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0)
    (hj : MatchedJumps (cutReadout 2 (d, g))) :
    S44.NoCommonChildAfter (cutReadout 2 (d, g)) (cutReadout 2 (d, g)) := by
  intro _ _ n ch hch hn
  obtain ⟨a, _, ha, _⟩ := hj.1 n ch hch
  exact (hn (unseparated_target hd hg h0 ha.2.1)).elim

theorem diagonal_compatibility {d : S05.MarkedD} {g : S05.Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0)
    (hj : MatchedJumps (cutReadout 2 (d, g))) :
    CompatibleBranches (cutReadout 2 (d, g)) (cutReadout 2 (d, g)) ∧
      S44.NoCommonChildAfter (cutReadout 2 (d, g)) (cutReadout 2 (d, g)) :=
  ⟨compatibleBranches_self _, noCommonChildAfter_self hd hg h0 hj⟩

end CriticalFK.P474

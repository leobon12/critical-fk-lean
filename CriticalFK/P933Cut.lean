import CriticalFK.P933ForkData

/-! The crossing already determines an actual negative raw/pinched record.
What remains in the geometric gap is its identification with Q13_fork. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P933
open S07

theorem crossing_record {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0}
    (hm : MatchedJumps (S44.branchInField w.1 c w.2))
    (hc : Crossing (P474.inputPath c w) a u t) :
    ∃ n raw ch, S05.rawCut 2 w.1 (inputGeometry c w) n = some raw ∧
      ch = S05.pinchChild 2 w.1 (inputGeometry c w) raw ∧
      jumpComponent (S44.branchInField w.1 c w.2) t a = some ch ∧
      ch.positive = false ∧ ch.time = t ∧ ch.side = toBool a ∧
      ch.perimeter = sideLeft (P474.inputPath c w) a t -
        sidePath (P474.inputPath c w) a t := by
  obtain ⟨ch, hch⟩ := P229.component_some hm hc.1
  obtain ⟨n, hn, ht, ha⟩ := P229.component_mem hch
  obtain ⟨_, hsize, hsign⟩ := P229.component_jump hm hch
  have hneg : sideJump (branchPath (S44.branchInField w.1 c w.2)) a t < 0 :=
    crossing_negative hc
  have hfalse : ch.positive = false := by
    cases hp : ch.positive
    · rfl
    · exact (lt_asymm (hsign.1 hp) hneg).elim
  have hper : ch.perimeter = sideLeft (P474.inputPath c w) a t -
      sidePath (P474.inputPath c w) a t := by
    rw [hsize, abs_of_neg hneg, sideJump]
    exact neg_sub _ _
  change (S05.rawCut 2 w.1 (inputGeometry c w) n).map
    (S05.pinchChild 2 w.1 (inputGeometry c w)) = some ch at hn
  cases hr : S05.rawCut 2 w.1 (inputGeometry c w) n with
  | none => simp [hr] at hn
  | some raw =>
    have hp : S05.pinchChild 2 w.1 (inputGeometry c w) raw = ch := by
      simpa only [hr, Option.map_some, Option.some.injEq] using hn
    exact ⟨n, raw, ch, hr, hp.symm, hch, hfalse, ht, ha, hper⟩

end CriticalFK.P933

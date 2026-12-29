import CriticalFK.P927Assembly
import CriticalFK.P475Switch

/-! The repaired reader of P927 is the reader of P474 for the installed definitions. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P927
open S05 P474

theorem closedChart_component (U : Set ℂ) :
    (fun z => if ‖z‖ ≤ 1 then componentChart U z else 0) = componentChart U :=
  closedComponentChart_eq (fun f z hz => by
    unfold S05.radialExtension; rw [ite_eq_right (not_lt.2 hz.le), ite_eq_right hz.ne']) U

theorem closedState_stateAt (γ : ℝ) (d : MarkedD) (g : Geometry) (s : ℝ≥0) :
    closedState (stateAt γ d g s) = stateAt γ d g s := by
  unfold closedState stateAt
  dsimp only
  rw [closedChart_component]

theorem rawRecord_eq (γ : ℝ) (d : MarkedD) (g : Geometry) (q : ℂ) (i : Bool) :
    rawRecord γ d g q i = P474.rawRecord γ d g q i := by
  unfold rawRecord closedRecord P474.rawRecord
  dsimp only
  rw [closedChart_component]

theorem rawCut_eq (γ : ℝ) (d : MarkedD) (g : Geometry) (n : ℕ) :
    rawCut γ d g n = S05.rawCut γ d g n := by
  unfold rawCut S05.rawCut
  dsimp only
  by_cases h : P100.Cuts d g (rationalPoint n) ∧
      n = firstProbe (bornRegion d g (rationalPoint n))
  · rw [ite_eq_left h, ite_eq_left ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2, h.1.2.2.2⟩, rawRecord_eq]
    rfl
  · rw [ite_eq_right h, ite_eq_right fun k => h ⟨⟨k.1, k.2.1, k.2.2.1, k.2.2.2.2⟩, k.2.2.2.1⟩]

theorem run_eq (d : MarkedD) (g : Geometry) : run 2 d g = S05.pinchRun 2 d g := by
  have hr : (fun t => ((S05.run 2 d g).remaining t).map closedState) =
      (S05.run 2 d g).remaining := by
    funext t
    simp only [S05.run]
    split_ifs
    · simp only [Option.map_some, closedState_stateAt]
    · rfl
  have ho : (fun n => (rawCut 2 d g n).map (pinchChild 2 d g)) =
      fun n => (S05.rawCut 2 d g n).map (pinchChild 2 d g) := by
    funext n; rw [rawCut_eq]
  unfold run S05.pinchRun
  rw [hr, ho]
  rw [← P475.lengthReadout_two_of d g]
  rfl

theorem seedReadout_eq : seedReadout = P474.seedReadout := by
  funext p
  unfold seedReadout
  rw [run_eq]
  rfl

theorem gap1_of_repaired (h : Gap1_repaired) : P474.Gap1 := by
  intro μ hμ
  rw [← seedReadout_eq]
  exact h μ hμ

end CriticalFK.P927

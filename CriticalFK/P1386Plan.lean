import CriticalFK.P1386Main
import CriticalFK.P1384Plan

/-! P1386, plan for `P703.Gap5`: the quarter turn for the maps with exactly n edges. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace CriticalFK.P1386
open CriticalFK.I01

/-- Recoupling for the maps with exactly n edges with all readings, keeping the law of the chart of each stage. This is
`P1384.Gap1` itself: NOT a second task; whoever proves `P1384.Gap1` closes this one. Here only label 0 (extremal
lengths, unit one) in the charts `sphere` and `marks` is read, but `L7_27_actual` asks for all readings. -/
def Gap1 : Prop := P1384.Gap1

/-- "All pieces of a request are valid" is eventually constant. This is `P548.Gap1`, which P1513 proves: NOT a new
task; put `CriticalFK.P1513.Gap1_of` here. -/
def Gap2 : Prop := P548.Gap1

/-- "The mosaic is admissible" is eventually constant. -/
def Gap3 : Prop := P548.Gap2

/-- A quarter turn does not change the readings, exactly n edges. -/
theorem Gap5_plan (g1 : CriticalFK.P1386.Gap1) (g2 : CriticalFK.P1386.Gap2) (g3 : CriticalFK.P1386.Gap3)
    (hfam : CriticalFK.I01.SurfaceFamilyExists) (h27 : CriticalFK.I01.L7_27_actual) (h84 : CriticalFK.I01.C8_4b)
    (h82 : CriticalFK.I01.L8_2_similarity_actual) (hc : CriticalFK.I01.FieldCompanionExtension) :
    CriticalFK.P703.Gap5 := by
  intro n Ω _ x hx hl
  obtain ⟨Ω', m, y, r, hr, hy, hxy, hyl⟩ := g1 n Ω x hx
  have h := quarter hfam h27 h84 h82 hc hx hl hr hy (P548.settled_of g2 g3 (Or.inr ⟨_, hy.1⟩) hy.2.1) hxy
    (T := sizeUnits b (n ∘ r)) (fun _ _ => ⟨b_pos _, one_pos⟩) (fun _ => rfl) hyl
  filter_upwards [h] with ω hω
  exact Eventually.of_forall fun z i => by rw [hω, hω]

end CriticalFK.P1386
#print axioms CriticalFK.P1386.Gap5_plan

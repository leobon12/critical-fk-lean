import CriticalFK.P1417Bootstrap
import CriticalFK.P1423Repair

/-! P1417. `P523.Gap4`, exactly as stated, from `OrdinaryExtractionExists` and the cover input with
the repaired upper event. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace CriticalFK.P1417

/-- The premise "the units diverge" of `FiniteUpperSelections` is not needed. -/
theorem Gap4_of_repaired (hex : CriticalFK.I01.OrdinaryExtractionExists)
    (hin : CriticalFK.P1423.OrdinaryShortcutInput) : CriticalFK.P523.Gap4 := by
  intro hU hL ξ D hD
  obtain ⟨q, a, b, hq, hq8, ha, hb, h⟩ := hin ξ D hD
  obtain ⟨e, he, hsel⟩ := selections hex (P1423.shortcutInput_old hin) hU hL ξ D hD hq hq8 ha hb
    (fun Ω _ x => P1423.extractionInput_old (h Ω x))
    (fun Ω _ x => (h Ω x).2.2.2.2.2.2)
  exact ⟨e, he, fun j hj _ => hsel j hj⟩

end CriticalFK.P1417

#print axioms CriticalFK.P1417.Gap4_of_repaired
#print axioms CriticalFK.P523.Gap4

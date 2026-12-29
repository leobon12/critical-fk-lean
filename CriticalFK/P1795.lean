import CriticalFK.P1629Compiler
import CriticalFK.P1618
import CriticalFK.P1619

/-! P1795: `P1629.Gap12`: a new filling of a hole of the chart does not change the discrepancies. All coordinates stay (`P1619.Scene.coordinates`);
that the hole is a hole of the new chart is `P1158.Gap7` (P1618). -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1795

theorem Gap12_of : CriticalFK.P1629.Gap12 := by
  intro c bound P l m x x' D D' ρ hP h ht hd hf hm ha
  obtain ⟨e, hh, -⟩ := P1618.Gap7_of c bound P l m x x' D D' ρ hP h ht hd hf hm ha
  rw [P1619.Scene.coordinates (S := ⟨h, ht, hd, hf, hm.1.2, ⟨ha, e⟩, hm.2, hh⟩)]

end CriticalFK.P1795
#print axioms CriticalFK.P1795.Gap12_of

import CriticalFK.P1315Clean

/-! P1315: `P552.Gap5`, the measurable finite extremal-length decoder. No hypotheses. -/
namespace CriticalFK.P1315

theorem increasing : Increasing := P535.extremalLength_iUnion Gap1_of Gap2_of Gap3_of

theorem Gap5_of : CriticalFK.P552.Gap5 := by
  rw [← Gap5For_coordinate, coordinate_eq]
  exact Gap5_clean

#print axioms increasing
#print axioms value_eq
#print axioms Gap5_of
end CriticalFK.P1315

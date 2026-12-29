import CriticalFK.P1101Completion

/-! Total-variation completion of the finite joint observation laws. -/
namespace CriticalFK.P1101

/-- Every signed local joint law has a probability limit in total variation. -/
theorem Gap2_of : CriticalFK.P1023.Gap2 :=
  Gap2_of_outline uniformCompletion uniformRealization

#print axioms Gap2_of
end CriticalFK.P1101

import CriticalFK.P706Plan

/-! The preliminary coupling's whole-plane marginal, after the S43 alias migration. -/

set_option autoImplicit false

namespace CriticalFK.P868

/-- `ST3.IsWholePlaneNestedCLE4` is now an abbreviation for the S43 predicate,
so the required marginal is already a clause of the preliminary coupling. -/
theorem Gap1_of : CriticalFK.P706.Gap1 := by
  intro h
  exact (h.1 false).1.2.2.2.2.1

#print axioms Gap1_of

end CriticalFK.P868

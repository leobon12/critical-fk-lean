import CriticalFK.P1104Coverage

/-! Every eligible occurrence either is the selected cell's spherical rim
or belongs to any matching occurrence injection. -/

namespace CriticalFK.P1104

theorem Gap1_of : CriticalFK.P1008.Gap1 :=
  Gap1_outline cell_coverage

end CriticalFK.P1104

#print axioms CriticalFK.P1104.Gap1_of

import CriticalFK.P951Fresh
import CriticalFK.P951Prefixes

/-! P951: eligible prefixes survive every certified slot update. -/
namespace CriticalFK.P951

theorem Gap2_of : CriticalFK.P799.Gap2 :=
  Gap2_plan slotPrefixes_of replacementFresh_of

end CriticalFK.P951

#print axioms CriticalFK.P951.Gap2_of

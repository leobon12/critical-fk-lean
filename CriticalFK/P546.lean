import CriticalFK.P521
import CriticalFK.P374

/-! P546: the two assembly steps of group 47. The weak extraction input follows from the quantitative
one (P521); the density of shortcuts follows from the general theorem of P374. -/
noncomputable section
namespace CriticalFK.P546

theorem OrdinaryExtractionInput_of (h1 : CriticalFK.I01.OrdinaryShortcutInput) :
    CriticalFK.I01.OrdinaryExtractionInput :=
  P521.extractionInput_of_shortcutInput h1

theorem L9_5_density_actual_of (h1 : CriticalFK.I01.OrdinaryShortcutInput)
    (h2 : CriticalFK.I01.ShortcutTransfer_actual) : CriticalFK.I01.L9_5_density_actual :=
  I01.L9_5_density_actual_of P374.L9_5_density_of h1 h2

#print axioms OrdinaryExtractionInput_of
#print axioms L9_5_density_actual_of
end CriticalFK.P546

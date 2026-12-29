import CriticalFK.P587Overflow
import CriticalFK.P587Charged
import CriticalFK.I01TopActual11Code

namespace CriticalFK.P587

/-- pp.199, 210: the three parts together. -/
theorem CodeDomination_actual_of (h1 : CriticalFK.I01.U10_3_helpers_actual)
    (h2 : CriticalFK.I01.MainRawDomination) (h3 : CriticalFK.I01.HelperProbability)
    (h4 : CriticalFK.I01.AddressScaleBounds) : CriticalFK.I01.CodeDomination_actual :=
  I01.TopActual11Code.CodeDomination_actual_of (CodeExtraction_actual_of h4)
    (BinOverflow_actual_of h2 h3 h4) (ChargedCode_actual_of h1 h2 h3 h4) h3

#check @CodeExtraction_actual_of
#check @BinOverflow_actual_of
#check @ChargedCode_actual_of
#check @CodeDomination_actual_of
#print axioms CodeExtraction_actual_of
#print axioms BinOverflow_actual_of
#print axioms ChargedCode_actual_of
#print axioms CodeDomination_actual_of
end CriticalFK.P587

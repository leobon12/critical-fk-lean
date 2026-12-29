import CriticalFK.P526Curves
import CriticalFK.I01TopMetric
import CriticalFK.I01StatementsSpine

/-! P526: finished theorems. The diameter from the endpoint modulus, the identification, and P10.10
from its three parts. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P526

theorem U10_10_identification_of (hmod : I01.U10_10_contradiction) (hP : I01.P8_5) (hC : I01.CompanionIdentification)
    (hM : S02.P2_16) : I01.U10_10_identification :=
  U10_10_identification_core hP hC (fun ξ D hD => hM.1 ξ D hD) hmod
    (lowerAE_of hP hM) (upperAE_of hM)

theorem U10_10_diameter_sphere_of (hmod : I01.U10_10_contradiction)
    (hE : I01.CommonExtractionExists) (hR : I01.P9_9) (hP : I01.P8_5) :
    I01.U10_10_diameter_sphere := U10_10_diameter_sphere_core hE hR hP hmod

theorem P10_10_of (hmod : I01.U10_10_contradiction) (hdiam : I01.U10_10_diameter_sphere)
    (hid : I01.U10_10_identification) : I01.P10_10 := I01.P10_10_of hmod hdiam hid

end CriticalFK.P526

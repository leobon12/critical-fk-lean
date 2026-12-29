import CriticalFK.P1426
import CriticalFK.P1428Main
import CriticalFK.P1429
import CriticalFK.P1497Main

/-! `P1330.Gap3`: the nuisance discrepancies of the completed reference are of order √P. -/
noncomputable section
namespace CriticalFK.P1497
open I01

/-- The scaled normalizer of the completion stage is bounded below for bounded rows. -/
theorem lower_mass_all (c : FiniteChartCode) (hc : c.Separable) : P1298.LowerMass c :=
  P1298.lower_mass c (P1429.Gap4_of P1426.Gap1_of P1427.Gap2_of P1428.Gap3_of c hc)

theorem Gap3_of (hB : I01.BlockReadoutBorel) : CriticalFK.P1330.Gap3 :=
  tails_of_lower hB lower_mass_all

end CriticalFK.P1497

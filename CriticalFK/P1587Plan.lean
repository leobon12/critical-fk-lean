import CriticalFK.P1587Outside
import CriticalFK.P1587Shown
import CriticalFK.P964
import CriticalFK.P965Final
import CriticalFK.P967Disks

/-! `P1432.Gap2` from pieces of other plans; there is no own gap. A disk around K is shown by the chart with one terminal at time
zero of the caller. Proved here (`P1587*`): schedule, code, lattice type, entries, places, protection, the limit of the finite
cells (`limitCells`) and the outside flags (`outsideStaysOut`). Open pieces of other plans: `P867.Gap2`, `P867.Gap3`
(independence of the code), `P599.Gap1`, `P599.Gap2` (convergence of the cut). -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace CriticalFK.P1587
open I01

theorem Gap2_plan (k2 : CriticalFK.P867.Gap2) (k3 : CriticalFK.P867.Gap3)
    (g1 : CriticalFK.P599.Gap1) (g2 : CriticalFK.P599.Gap2)
    (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem)
    (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1432.Gap2 :=
  Gap2_of_shown fun _ _ _ _ _ _ hb _ U hK =>
    disksShown (limitCells hT hF) (outsideStaysOut hT hF hC h9) (P964.Gap3_of hT hF) (P965.Gap4_of hT hF) k2 k3 g1 g2
      P967.cut_borel P967.readout_borel hb hK U

end CriticalFK.P1587
#print axioms CriticalFK.P1587.Gap2_plan

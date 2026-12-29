import CriticalFK.P1162Main
import CriticalFK.P1157Final
import CriticalFK.P1161

/-! P1162: the readers for charts with a reservoir, from named steps and the pieces Gap2, Gap3,
Gap4 of the plan of P594 (Gap1 is P1157, Gap5 is P1161). -/
namespace CriticalFK.P1162

theorem PairBlockReadersRes_of (hread : CriticalFK.I01.BlockReadoutBorel)
    (hcut : CriticalFK.I01.ChartCutBorel) (hR : CriticalFK.S13.U7_4_reservoir)
    (hp : CriticalFK.I01.ScaleParameterActual) (hg : CriticalFK.I01.L7_15_projector_exists_actual)
    (h2 : CriticalFK.P594.Gap2) (h3 : CriticalFK.P594.Gap3) (h4 : CriticalFK.P594.Gap4) :
    PairBlockReadersRes :=
  PairBlockReadersRes_core hread (P1157.Gap1_of hread hcut) h2 h3 h4 P1161.Gap5_of hR hp hg

end CriticalFK.P1162

#print axioms CriticalFK.P1162.PairBlockReadersRes_of

import CriticalFK.P594Close
import CriticalFK.P594Reconstruct
import CriticalFK.P1694Gap8
import CriticalFK.P1162

/-! `I01.UnitReaders` (one reader of the tree near a chart for maps of random and of exact size) from the finished pieces of P594. -/

theorem CriticalFK.P594.UnitReaders_of (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem)
    (hR : CriticalFK.S13.U7_4_reservoir) (hp : CriticalFK.I01.ScaleParameterActual)
    (hg : CriticalFK.I01.L7_15_projector_exists_actual) : CriticalFK.I01.UnitReaders :=
  have hread := CriticalFK.P967.readout_borel
  have hcut := CriticalFK.P967.cut_borel
  CriticalFK.P594.UnitReaders_plan
    (CriticalFK.P1162.Gap6_of_res (CriticalFK.P1162.PairBlockReadersRes_of hread hcut hR hp hg
      (CriticalFK.P1158.Gap2_of hread hcut) (CriticalFK.P1159.Gap3_of k1 k2 hcut hread) (CriticalFK.P1160.Gap4_of k1 k2)))
    (CriticalFK.P594.PairReconstruct_closed k1 k2) (CriticalFK.P1694.Gap8_of k1 k2 hcut hread)
#print axioms CriticalFK.P594.UnitReaders_of

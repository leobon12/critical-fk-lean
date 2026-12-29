import CriticalFK.I01TopActual7

/-! Assembly of the four Borel readers in Lemma 7.15. -/
namespace CriticalFK.P560

theorem L7_15_readers_of
    (hs : CriticalFK.I01.ScaleParameterActual)
    (hg : CriticalFK.I01.L7_15_projector_exists_actual)
    (hr : CriticalFK.I01.TreeChartReconstruct)
    (hq : CriticalFK.I01.TreeChartRead) : CriticalFK.I01.L7_15_readers :=
  CriticalFK.I01.L7_15_readers_of hs hg hr hq

end CriticalFK.P560

#print axioms CriticalFK.P560.L7_15_readers_of

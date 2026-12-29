import CriticalFK.P1169Main
import CriticalFK.P1195
/-! `P1085.Gap2`, now that the outer traces (P1195) are proved. -/
theorem CriticalFK.P1169.Gap2_of (hq : CriticalFK.S44.Q13_chart) (hf : CriticalFK.S44.Q13_fresh)
    (hT : CriticalFK.S44.Q13_transport) (h2 : CriticalFK.S44.CritMap_exists) (h3 : CriticalFK.S44.Q13_trunk)
    (h4 : CriticalFK.S44.Q13_loops) (h5 : CriticalFK.S44.Q13_dense) : CriticalFK.P1085.Gap2 :=
  CriticalFK.P1169.Gap2_of_outer hq hf (CriticalFK.P1195.Gap2_of hT h2 h3 h4 h5)

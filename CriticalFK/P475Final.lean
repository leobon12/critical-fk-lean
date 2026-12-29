import CriticalFK.P475Survive
import CriticalFK.P475Field

/-! P475: the theorems `S44.R_coupling` and `S44.R_nodes` from named statements of S43 and S44. -/
set_option autoImplicit false
noncomputable section
namespace CriticalFK.P475
open S44

/-- **`S44.R_coupling`**, the recursion with the nested loops. -/
theorem R_coupling_of (h1 : CriticalFK.S43.U6_1a) (h2 : CriticalFK.S43.NestedDisk) (h3 : CriticalFK.S44.Q13_trunk) (h4 : CriticalFK.S44.CritMap_exists)
    (h5 : CriticalFK.S44.TourUnique) (h6 : CriticalFK.S44.Q13_transport) (h7 : CriticalFK.S44.Q13_loops) (h8 : CriticalFK.S44.Q13_grid)
    (h9 : CriticalFK.S44.Q13_fresh) (h10 : CriticalFK.S44.P5_3) (h11 : CriticalFK.S44.Q17_return) : CriticalFK.S44.R_coupling :=
  coupling ⟨h1, h3, h4, h5, h6, h7, h9, h10, h11⟩ h8 h2

/-- **`S44.R_nodes`**, geometry, fields and loops at the nodes. -/
theorem R_nodes_of (h1 : CriticalFK.S43.U6_1a) (h2 : CriticalFK.S43.NestedDisk) (h3 : CriticalFK.S44.Q13_trunk) (h4 : CriticalFK.S44.CritMap_exists)
    (h5 : CriticalFK.S44.TourUnique) (h6 : CriticalFK.S44.Q13_transport) (h7 : CriticalFK.S44.Q13_loops) (h8 : CriticalFK.S44.Q13_grid)
    (h9 : CriticalFK.S44.Q13_fresh) (h10 : CriticalFK.S44.P5_3) (h11 : CriticalFK.S44.Q17_return) : CriticalFK.S44.R_nodes := by
  have I : Inp := ⟨h1, h3, h4, h5, h6, h7, h9, h10, h11⟩
  intro s c hs
  have hQ := R_coupling_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 s c hs
  exact ⟨nodeGeometry I hs hQ.2.1, nodeField I h8 hs hQ.2.1, loopsSurvive I h8 hs hQ⟩

end CriticalFK.P475

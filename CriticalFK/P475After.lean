import CriticalFK.P475Mark

/-! P475: **`S44.R_marked` and `S44.R_jumpNodes`** from named statements of S43 and S44 and two equations for the texts of the definitions.
The equations are no mathematics: `lengthReadout_two` is the new text of `S05.lengthReadout` at charge 2, `outside` follows from the new
text of `S05.radialExtension`. The final theorems `R_marked_of`, `R_jumpNodes_of` are these two theorems with the two equations inserted. -/
set_option autoImplicit false
noncomputable section
namespace CriticalFK.P475
open S44

theorem R_marked_after (lengthReadout_two : LengthReadoutTwo) (outside : P463.Outside)
    (h1 : CriticalFK.S43.U6_1a) (h2 : CriticalFK.S43.NestedDisk) (h3 : CriticalFK.S44.Q13_trunk) (h4 : CriticalFK.S44.CritMap_exists)
    (h5 : CriticalFK.S44.TourUnique) (h6 : CriticalFK.S44.Q13_transport) (h7 : CriticalFK.S44.Q13_loops) (h8 : CriticalFK.S44.Q13_grid)
    (h9 : CriticalFK.S44.Q13_fresh) (h10 : CriticalFK.S44.P5_3) (h11 : CriticalFK.S44.Q17_return) (h12 : CriticalFK.S44.Q17_clock) :
    CriticalFK.S44.R_marked :=
  marked_two lengthReadout_two outside ⟨h1, h3, h4, h5, h6, h7, h9, h10, h11⟩ h12 (R_coupling_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)

theorem R_jumpNodes_after (lengthReadout_two : LengthReadoutTwo) (outside : P463.Outside)
    (h1 : CriticalFK.S43.U6_1a) (h3 : CriticalFK.S44.Q13_trunk) (h4 : CriticalFK.S44.CritMap_exists)
    (h5 : CriticalFK.S44.TourUnique) (h6 : CriticalFK.S44.Q13_transport) (h7 : CriticalFK.S44.Q13_loops)
    (h9 : CriticalFK.S44.Q13_fresh) (h10 : CriticalFK.S44.P5_3) (h11 : CriticalFK.S44.Q17_return) (h12 : CriticalFK.S44.Q17_clock) :
    CriticalFK.S44.R_jumpNodes :=
  jumpNodes_two lengthReadout_two outside ⟨h1, h3, h4, h5, h6, h7, h9, h10, h11⟩ h12

end CriticalFK.P475

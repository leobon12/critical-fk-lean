import CriticalFK.P475After
import CriticalFK.P475Switch
namespace CriticalFK.P475
open S44

theorem R_marked_of (h1 : CriticalFK.S43.U6_1a) (h2 : CriticalFK.S43.NestedDisk) (h3 : CriticalFK.S44.Q13_trunk) (h4 : CriticalFK.S44.CritMap_exists)
    (h5 : CriticalFK.S44.TourUnique) (h6 : CriticalFK.S44.Q13_transport) (h7 : CriticalFK.S44.Q13_loops) (h8 : CriticalFK.S44.Q13_grid)
    (h9 : CriticalFK.S44.Q13_fresh) (h10 : CriticalFK.S44.P5_3) (h11 : CriticalFK.S44.Q17_return) (h12 : CriticalFK.S44.Q17_clock) :
    CriticalFK.S44.R_marked :=
  R_marked_after lengthReadout_two_of outside_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

theorem R_jumpNodes_of (h1 : CriticalFK.S43.U6_1a) (h3 : CriticalFK.S44.Q13_trunk) (h4 : CriticalFK.S44.CritMap_exists)
    (h5 : CriticalFK.S44.TourUnique) (h6 : CriticalFK.S44.Q13_transport) (h7 : CriticalFK.S44.Q13_loops)
    (h9 : CriticalFK.S44.Q13_fresh) (h10 : CriticalFK.S44.P5_3) (h11 : CriticalFK.S44.Q17_return) (h12 : CriticalFK.S44.Q17_clock) :
    CriticalFK.S44.R_jumpNodes :=
  R_jumpNodes_after lengthReadout_two_of outside_of h1 h3 h4 h5 h6 h7 h9 h10 h11 h12

end CriticalFK.P475

import CriticalFK.P801Plan
import CriticalFK.P1012Final
import CriticalFK.P1019Final
import CriticalFK.P1022Final
import CriticalFK.P1023Final

/-! The nested loops of the whole sphere: existence, uniqueness, limit along all radii, and the coupling with large disks
(page 86; Kemppainen and Werner). From the closed lemmas of the plan P801. -/
namespace CriticalFK.P801

theorem WholePlane_of (h1 : CriticalFK.S43.U6_1a) (h2 : CriticalFK.S43.U6_1a_signs) :
    CriticalFK.S43.WholePlane :=
  WholePlane_plan h1 P1012.Gap1_of (P1019.Gap3_of h2) P1022.Gap7_of P1023.Gap8_of

theorem WholePlaneLocalCoupling_of (h1 : CriticalFK.S43.U6_1a) (h2 : CriticalFK.S43.U6_1a_signs) :
    CriticalFK.S43.WholePlaneLocalCoupling :=
  WholePlaneLocalCoupling_plan h1 P1012.Gap1_of (P1019.Gap3_of h2) P1022.Gap7_of P1023.Gap8_of

#print axioms WholePlane_of
#print axioms WholePlaneLocalCoupling_of

end CriticalFK.P801

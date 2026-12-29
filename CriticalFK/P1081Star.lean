import CriticalFK.P1182
import CriticalFK.P1080Final

/-! P1081: `P1014.Gap2` from the comparison of stars alone (the plan of P1081 with six pieces is not needed). -/

theorem CriticalFK.P1081.Gap2_of (h : CriticalFK.S02.CLE4SphereLaw) : CriticalFK.P1014.Gap2 :=
  CriticalFK.P1182.gap2_of_star (CriticalFK.P1080.Gap1_of h)

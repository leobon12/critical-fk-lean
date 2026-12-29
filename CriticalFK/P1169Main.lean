import CriticalFK.P1169Bridge
import CriticalFK.P1064Plan
import CriticalFK.P1194Main

/-! P1169: `P1085.Gap2` from the outer traces, the lemma `P1064.Gap2`, which the
P1195 owns. The inner traces are proved in P1194. Nothing else is missing. -/
set_option autoImplicit false
namespace CriticalFK.P1169

theorem Gap2_of_outer (hq : S44.Q13_chart) (hf : S44.Q13_fresh)
    (h2 : P1064.Gap2) : CriticalFK.P1085.Gap2 := by
  intro hG hF
  exact Gap2_of_inner_outer (P1194.Gap1_of hF) (h2 hF hq hf) hG hF

end CriticalFK.P1169

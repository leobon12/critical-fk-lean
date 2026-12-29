import CriticalFK.P1338Main
import CriticalFK.P1345Final

/-! P1338: **`P1345.Gap1` and `P881.Gap5`**: transports have bounded values at the formal points. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P1338
open I01 S08 P965 P1645 P1647

theorem trichotomy : CriticalFK.P1345.Trichotomy := by
  intro Ω _ p ω h m G i i' r r' hi hi' k k'
  rcases port_fat G hi hi' k k' with H | H | H
  · exact .inl (H.mono fun j hj e b ⟨v, h1, h2⟩ => hj v e b h1 h2)
  · refine .inr (.inl (H.mono fun j hj e b ⟨v, h1, h2⟩ => (hj v e b h1 h2).imp_right ?_))
    rintro ⟨a, t, rfl, h3, h4⟩
    exact ⟨t, h3, rfl, by exact_mod_cast h4⟩
  · refine .inr (.inr fun N => (H N).mono fun j ⟨B, h1, h2⟩ => ⟨B, h1, fun b hb => ?_⟩)
    obtain ⟨v, e, h3, h4⟩ := h2 b hb
    exact ⟨e, v, h3, h4⟩

/-- **Transports are bounded at the points with one unit of discrepancy.** -/
theorem Gap1_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P1345.Gap1 :=
  CriticalFK.P1345.Gap1_from hT hF trichotomy

/-- **`P881.Gap5`.** -/
theorem Gap5_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P881.Gap5 :=
  CriticalFK.P1345.P881_Gap5_of (Gap1_of hT hF)

end CriticalFK.P1338
#print axioms CriticalFK.P1338.Gap1_of
#print axioms CriticalFK.P1338.Gap5_of

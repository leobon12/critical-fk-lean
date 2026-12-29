import CriticalFK.P1169Final
import CriticalFK.P1064Defs

/-! P1169: the traces of the nodes are the statements `P1064.InnerTraces` and
`P1064.OuterTraces`. So one proof of them serves both tasks. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace CriticalFK.P1169

theorem nodeTraces_iff :
    NodeTraces ↔ P1064.InnerTraces ∧ P1064.OuterTraces := by
  constructor
  · intro ht
    constructor
    · intro U hU c
      filter_upwards [ht U hU c] with h hh s hne hs
      cases s with
      | nil => exact absurd rfl hne
      | cons i s => exact (hh i s hs).1
    · intro U hU c
      filter_upwards [ht U hU c] with h hh i s hs
      exact (hh i s hs).2
  · rintro ⟨h1, h2⟩ U hU c
    filter_upwards [h1 U hU c, h2 U hU c] with h a b i s hs
    exact ⟨a (i :: s) (List.cons_ne_nil _ _) hs, b i s hs⟩

theorem Gap2_of_inner_outer (h1 : P1064.InnerTraces) (h2 : P1064.OuterTraces) :
    CriticalFK.P1085.Gap2 :=
  Gap2_of_traces (nodeTraces_iff.2 ⟨h1, h2⟩)

end CriticalFK.P1169

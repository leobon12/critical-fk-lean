import CriticalFK.P2017Room

/-! P2017. **`P1925.Gap4`**: near a typical scale the rough places of the rims of the births are finitely many continuous functions of the scales, in one
order, and a loose caller has a positive share of slots to choose from. `gap_of` (`P2017Seq`) makes this out of two statements about sequences of charts:
`rough_hit no_break` (`P2017Rough`, `P2017Ports`) and `room` (`P2017Room`). -/
namespace CriticalFK.P2017

/-- **`P1925.Gap4`**, without hypotheses. -/
theorem Gap4_of : CriticalFK.P1925.Gap4 := gap_of (rough_hit no_break) room

end CriticalFK.P2017
#print axioms CriticalFK.P2017.Gap4_of

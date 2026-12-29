import CriticalFK.P969Main
import CriticalFK.P548Plan

/-! P969: `P551.Gap8` from one named statement and one piece of the plan P548. -/
namespace CriticalFK.P969

/-- With `P1513.Gap1_of` in the place of `h1` this is the theorem `Gap8_of` which the task asks for. -/
theorem Gap8_of_valid (hm : CriticalFK.I01.MosaicLimitsExist) (h1 : CriticalFK.P548.Gap1) : CriticalFK.P551.Gap8 :=
  rawTransport_of hm fun Ω _ p hp hl => h1 Ω p (Or.inl hp) hl

end CriticalFK.P969

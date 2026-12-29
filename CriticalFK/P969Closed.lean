import CriticalFK.P969
import CriticalFK.P1513

/-! `P551.Gap8` with the piece of P1513 put in. -/
theorem CriticalFK.P969.Gap8_of (hm : CriticalFK.I01.MosaicLimitsExist) (h1 : CriticalFK.S48.TreeExists)
    (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P551.Gap8 :=
  CriticalFK.P969.Gap8_of_valid hm (CriticalFK.P1513.Gap1_of h1 h3)

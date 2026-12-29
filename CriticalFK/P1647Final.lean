import CriticalFK.P1647
import CriticalFK.P1647Fixed
import CriticalFK.P1645Plan
import CriticalFK.P1674Limit
import CriticalFK.P1675
import CriticalFK.P1676
import CriticalFK.P1677
import CriticalFK.P1678Final
import CriticalFK.P1679
import CriticalFK.P1680

/-! P1647: `P965.Gap6` from `P1645.Gap8`, the only piece which is still open; every other piece is proved. -/
namespace CriticalFK.P1647

/-- All readings are tame, given the piece on ring cuts. -/
theorem tame_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h8 : CriticalFK.P1645.Gap8) : P1645.SeenTame true :=
  h8 (P1680.Gap7_of hT hF (P1674.Gap1_of hT hF) (P1645.equal_of hT hF (P1674.Gap1_of hT hF)) (P1677.Gap4_of P1676.Gap3_of P1675.Gap2_of)
    (P1679.Gap6_of hT hF P1678.Gap5_of) P1675.Gap2_of)

/-- **`P965.Gap6`**; its two premises are not used. -/
theorem Gap6_wait (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h8 : CriticalFK.P1645.Gap8) : CriticalFK.P965.Gap6 :=
  fun _ _ => Gap6_repaired hT hF (tame_of hT hF h8) (TopsFixed_of hT hF)

end CriticalFK.P1647
#print axioms CriticalFK.P1647.Gap6_wait

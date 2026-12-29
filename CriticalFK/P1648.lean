import CriticalFK.P1648Main
import CriticalFK.P1648Tops
import CriticalFK.P1645Plan
import CriticalFK.P1674Limit
import CriticalFK.P1675
import CriticalFK.P1676
import CriticalFK.P1677
import CriticalFK.P1678Final
import CriticalFK.P1679
import CriticalFK.P1680
import CriticalFK.P1681

/-! P1648: `P965.Gap7`. Transports out of ring slices settle. The tame readings come from the pieces of the plan of P1645 (P1674 to P1681). -/
noncomputable section
namespace CriticalFK.P1648
open I01 P965

/-- All readings without ring cuts are tame: the pieces 1 to 7 of the plan of P1645, all proved. -/
theorem tame_false (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : P1645.SeenTame false :=
  have h1 := P1674.Gap1_of hT hF
  have h2 := P1675.Gap2_of
  P1680.Gap7_of hT hF h1 (P1645.equal_of hT hF h1) (P1677.Gap4_of P1676.Gap3_of h2) (P1679.Gap6_of hT hF P1678.Gap5_of) h2

/-- **Transports out of ring slices settle**, from the tame readings only. -/
theorem transports_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hS : P1645.SeenTame true) :
    TransportsFixed MosaicRequest.isChunk := Gap7_repaired hT hF hS (tops_fixed hT hF)

/-- `P965.Gap7` from the last piece `P1645.Gap8`. The two premises of `Gap7` are not used. -/
theorem Gap7_from (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h8 : P1645.Gap8) : CriticalFK.P965.Gap7 :=
  fun _ _ => transports_of hT hF (h8 (tame_false hT hF))

/-- **`P965.Gap7`.** -/
theorem Gap7_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P965.Gap7 :=
  Gap7_from hT hF (P1681.Gap8_of hT hF)

end CriticalFK.P1648
#print axioms CriticalFK.P1648.tame_false
#print axioms CriticalFK.P1648.tops_fixed
#print axioms CriticalFK.P1648.Gap7_from
#print axioms CriticalFK.P1648.Gap7_of
